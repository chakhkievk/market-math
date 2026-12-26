"""Check project proof dependencies, Lean references and registry consistency."""

import json
import re
import subprocess
import tomllib
from collections import Counter
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
)
LEAN_NAME = r"(?:_root_\.)?[\w]+(?:\.[\w]+)*"
NAMESPACE_COMMAND = re.compile(rf"^namespace\s+({LEAN_NAME})$")
SECTION_COMMAND = re.compile(rf"^(?:noncomputable\s+)?section(?:\s+({LEAN_NAME}))?$")
END_COMMAND = re.compile(rf"^end(?:\s+({LEAN_NAME}))?$")
THEOREM_COMMAND = re.compile(
    rf"^(?:@\[[^\]]+\]\s*)*"
    rf"(?P<modifiers>(?:(?:private|protected)\s+)*)"
    rf"(?:theorem|lemma)\s+(?P<name>{LEAN_NAME})(?=\s|:|\(|\{{|\[|$)"
)
THEOREM_KEYWORD = re.compile(r"\b(?:theorem|lemma)\b")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def require_unique(names, description):
    duplicates = sorted(name for name, count in Counter(names).items() if count > 1)
    require(not duplicates, f"Duplicate {description}: {', '.join(duplicates)}")


def lean_code(source, path):
    """Mask Lean comments and strings while retaining line boundaries."""
    code = []
    index = 0
    comment_depth = 0
    in_string = False
    escaped = False
    while index < len(source):
        if comment_depth:
            if source.startswith("/-", index):
                comment_depth += 1
                code.extend("  ")
                index += 2
            elif source.startswith("-/", index):
                comment_depth -= 1
                code.extend("  ")
                index += 2
            else:
                code.append("\n" if source[index] == "\n" else " ")
                index += 1
        elif in_string:
            character = source[index]
            code.append("\n" if character == "\n" else " ")
            index += 1
            if escaped:
                escaped = False
            elif character == "\\":
                escaped = True
            elif character == '"':
                in_string = False
        elif source.startswith("--", index):
            while index < len(source) and source[index] != "\n":
                code.append(" ")
                index += 1
        elif source.startswith("/-", index):
            comment_depth = 1
            code.extend("  ")
            index += 2
        elif source[index] == '"':
            in_string = True
            code.append(" ")
            index += 1
        else:
            code.append(source[index])
            index += 1
    require(comment_depth == 0, f"Unterminated block comment in {path}")
    return "".join(code)


def project_theorems(source, path):
    """Return canonical public theorem and lemma names from one project source file."""
    namespace = ()
    scopes = []
    declarations = []
    for line_number, raw_line in enumerate(lean_code(source, path).splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue

        namespace_match = NAMESPACE_COMMAND.fullmatch(line)
        if namespace_match:
            label = namespace_match.group(1)
            scopes.append(("namespace", label, namespace))
            if label.startswith("_root_."):
                namespace = tuple(label.removeprefix("_root_.").split("."))
            else:
                namespace += tuple(label.split("."))
            continue
        require(not re.match(r"^namespace\b", line),
                f"Unsupported namespace syntax in {path}:{line_number}")

        section_match = SECTION_COMMAND.fullmatch(line)
        if section_match:
            scopes.append(("section", section_match.group(1), namespace))
            continue
        require(not re.match(r"^(?:noncomputable\s+)?section\b", line),
                f"Unsupported section syntax in {path}:{line_number}")

        end_match = END_COMMAND.fullmatch(line)
        if end_match:
            require(scopes, f"Unmatched end in {path}:{line_number}")
            _, label, previous_namespace = scopes.pop()
            closing_label = end_match.group(1)
            require(closing_label is None or closing_label == label,
                    f"Mismatched end in {path}:{line_number}")
            namespace = previous_namespace
            continue
        require(not re.match(r"^end\b", line),
                f"Unsupported end syntax in {path}:{line_number}")

        theorem_match = THEOREM_COMMAND.match(line)
        if theorem_match:
            modifiers = theorem_match.group("modifiers").split()
            if "private" in modifiers:
                continue
            name = theorem_match.group("name")
            if name.startswith("_root_."):
                declarations.append(name.removeprefix("_root_."))
            else:
                declarations.append(".".join((*namespace, name)))
            continue
        require(not THEOREM_KEYWORD.search(line),
                f"Unsupported theorem syntax in {path}:{line_number}")

    require(not scopes, f"Unclosed namespace or section in {path}")
    return declarations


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
    audit_source = (ROOT / "MarketMathAudit.lean").read_text(encoding="utf-8")
    audit = lean_code(audit_source, Path("MarketMathAudit.lean"))
    expected = re.findall(r"^\s*#print axioms ([\w.]+)\s*$", audit, flags=re.MULTILINE)
    require_unique(expected, "explicit axiom targets")
    declared = []
    for path in sorted((ROOT / "MarketMath").rglob("*.lean")):
        source = path.read_text(encoding="utf-8")
        require(not re.search(r"^\s*(?:(?:private|protected)\s+)*(?:axiom|unsafe|partial)\b",
                              source, flags=re.MULTILINE),
                f"Found a forbidden declaration keyword in {path.relative_to(ROOT)}")
        declared.extend(project_theorems(source, path.relative_to(ROOT)))
    require_unique(declared, "project theorem declarations")
    missing = sorted(set(declared) - set(expected))
    unexpected = sorted(set(expected) - set(declared))
    require(not missing and not unexpected,
            f"Project theorems and explicit axiom checks must agree exactly; "
            f"missing checks: {missing}; unexpected checks: {unexpected}")

    recorded_proofs = {name for rule in rules.values() for name in rule["auditedTheorems"]}
    require(recorded_proofs <= set(expected), "Registry references unaudited theorems")
    references = sorted({name for rule in rules.values() for name in rule["leanDeclarations"]})
    for name in references:
        require(re.fullmatch(r"[\w.]+", name), f"Invalid Lean name: {name}")

    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT,
        input=audit_source + "\n" + "\n".join(f"#check {name}" for name in references) + "\n",
        encoding="utf-8", capture_output=True, check=False,
    )
    log = result.stdout + result.stderr
    require(result.returncode == 0, log)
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
