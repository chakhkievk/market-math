"""Check project proof dependencies, Lean references and registry consistency."""

import json
import re
import subprocess
import tomllib
from collections import Counter
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_NAME = r"(?!\d)\w+(?:\.(?!\d)\w+)*"
IMPORT_LINE = re.compile(rf"import (MarketMath\.{LEAN_NAME})")
AXIOM_LINE = re.compile(rf"#print axioms ({LEAN_NAME})")
AXIOM_REPORT = re.compile(
    rf"^'({LEAN_NAME})' "
    r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
    flags=re.MULTILINE,
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def require_unique(names, description):
    duplicates = sorted(name for name, count in Counter(names).items() if count > 1)
    require(not duplicates, f"Duplicate {description}: {', '.join(duplicates)}")


def parse_audit_manifest(audit):
    """Accept only project imports, explicit axiom targets and whole-line comments."""
    imports = []
    targets = []
    for line_number, raw_line in enumerate(audit.splitlines(), start=1):
        line = raw_line.strip()
        if not line or line.startswith("--"):
            continue
        if match := IMPORT_LINE.fullmatch(line):
            require(not targets, f"Import after axiom target on line {line_number}")
            imports.append(match.group(1))
        elif match := AXIOM_LINE.fullmatch(line):
            targets.append(match.group(1))
        else:
            raise SystemExit(f"Unsupported audit manifest syntax on line {line_number}: {line}")
    require(imports, "Audit manifest must import at least one module")
    require(targets, "Audit manifest must name at least one axiom target")
    require_unique(targets, "explicit axiom targets")
    return imports, targets


def build_audit_program(imports, targets, references):
    """Run the trusted compiled audit in the same environment as the explicit reports."""
    for name in references:
        require(re.fullmatch(LEAN_NAME, name), f"Invalid Lean name: {name}")
    lines = [*(f"import {name}" for name in imports),
             "import MarketMathAudit.Declarations", "",
             "run_cmd MarketMathAudit.auditProjectDeclarations", "",
             *(f"#print axioms {name}" for name in targets), "",
             *(f"#check {name}" for name in references)]
    return "\n".join(lines) + "\n"


def read_records(path, field):
    rows = json.loads((ROOT / "research" / path).read_text(encoding="utf-8"))[field]
    keyed = {item["id"]: item for item in rows}
    require(len(keyed) == len(rows), f"Duplicate IDs in {path}")
    return keyed


def verify_registry():
    sources = read_records("sources/catalog.json", "documents")
    rules = read_records("rule_registry/rules.json", "rules")
    obligations = read_records("proof_obligations/open.json", "obligations")
    questions = read_records("unresolved_questions/open.json", "questions")
    topics = read_records("coverage/matrix.json", "topics")
    statuses = {"discovered", "analyzed", "specified", "formalized", "verified",
                "ambiguous", "undocumented", "blocked", "outside_scope"}
    dimensions = {
        "sourceDocuments": {"none", "partial", "complete"},
        "ruleClauses": {"none", "partial", "complete"},
        "semanticFormalization": {"none", "foundations_or_interfaces", "local_clauses", "complete"},
        "proofs": {"none", "foundations_only", "local_clauses", "complete"},
        "crossModuleInteractions": {"none", "generic_only", "local_clauses", "complete"},
        "marketInstance": {"none", "clause_slice", "complete"},
    }
    for key, rule in rules.items():
        published = rule["source"]
        source = sources.get(published["id"])
        require(source and published["url"] == source["url"]
                and published["title"] == source["title"] and published["section"],
                f"Invalid source reference in {key}")
        require(set(rule["supportingSourceIds"]) <= sources.keys(),
                f"Unknown supporting source in {key}")
        require(set(rule["dependencies"]) <= rules.keys(), f"Unknown dependencies in {key}")
        require(set(rule["openObligations"]) <= obligations.keys(),
                f"Unknown obligations in {key}")
        require(rule["status"] in statuses, f"Unknown status in {key}")
        if rule["status"] in {"formalized", "verified"}:
            require(rule["leanDeclarations"] and rule["operativeRevisionDate"],
                    f"Missing declarations or operative revision in {key}")
        if rule["status"] == "verified":
            require(rule["auditedTheorems"], f"Missing proof references in {key}")
    for key, question in questions.items():
        require(question["status"] in statuses and question["obligation"] in obligations,
                f"Invalid unresolved question {key}")
    for key, topic in topics.items():
        require(set(topic["ruleIds"]) <= rules.keys() and set(topic["sourceIds"]) <= sources.keys()
                and set(topic["openObligations"]) <= obligations.keys(),
                f"Invalid references in coverage topic {key}")
        require(set(topic["dimensions"]) == dimensions.keys()
                and all(level in dimensions[name] for name, level in topic["dimensions"].items()),
                f"Invalid coverage dimensions in {key}")
    return sources, rules, topics


def verify_pins():
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    pin = next(package["rev"] for package in config["require"] if package["name"] == "mathlib")
    resolved = next(package["rev"] for package in manifest["packages"] if package["name"] == "mathlib")
    require(re.fullmatch(r"[a-f0-9]{40}", pin) and pin == resolved,
            "The Mathlib pin and manifest must agree on a full commit hash")
    require(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?",
                         (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()),
            "Expected an exact Lean version")


def audit_proofs(rules):
    manifest = (ROOT / "MarketMathAudit.lean").read_text(encoding="utf-8")
    imports, expected = parse_audit_manifest(manifest)

    recorded_proofs = {name for rule in rules.values() for name in rule["auditedTheorems"]}
    require(recorded_proofs <= set(expected), "Registry references unaudited theorems")
    references = sorted({name for rule in rules.values() for name in rule["leanDeclarations"]})

    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT, input=build_audit_program(imports, expected, references),
        encoding="utf-8", capture_output=True, check=False,
    )
    log = result.stdout + "\n" + result.stderr
    require(result.returncode == 0, log)
    require(re.search(r"^Audited [1-9]\d* compiled project declarations\.$", result.stdout, re.MULTILINE),
            "Missing compiled declaration audit result")
    reports = AXIOM_REPORT.findall(log)
    reported = [name for name, _ in reports]
    require_unique(reported, "axiom reports")
    require(set(reported) == set(expected),
            f"Missing or unexpected axiom reports:\n{log}")
    used = set()
    for name, report in reports:
        axioms = {axiom.strip() for axiom in report.split(",") if axiom.strip()}
        require(axioms <= ALLOWED_AXIOMS, f"{name} has unexpected axioms: {axioms - ALLOWED_AXIOMS}")
        used.update(axioms)
    return len(reports), sorted(used)


def main():
    sources, rules, topics = verify_registry()
    verify_pins()
    proofs, axioms = audit_proofs(rules)
    print(f"Checked {proofs} theorem declarations. Axioms used: {', '.join(axioms) or 'none'}.")
    print(f"Validated {len(sources)} sources, {len(rules)} rule records and {len(topics)} topics.")


if __name__ == "__main__":
    main()
