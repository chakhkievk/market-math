import unittest
from unittest.mock import patch

from scripts.audit import audit_proofs, build_audit_program, parse_audit_manifest


class AuditManifestTests(unittest.TestCase):
    def test_builds_program_from_supported_manifest_entries(self):
        imports, targets = parse_audit_manifest(
            "import MarketMath.Safe\n"
            "-- #print axioms MarketMath.Safe.commented\n"
            "#print axioms MarketMath.Safe.Φ_checked\n"
        )

        self.assertEqual(imports, ["MarketMath.Safe"])
        self.assertEqual(targets, ["MarketMath.Safe.Φ_checked"])
        self.assertEqual(
            build_audit_program(imports, targets, ["MarketMath.Safe.reference"]),
            "import MarketMath.Safe\n"
            "import MarketMathAudit.Declarations\n\n"
            "run_cmd MarketMathAudit.auditProjectDeclarations\n\n"
            "#print axioms MarketMath.Safe.Φ_checked\n\n"
            "#check MarketMath.Safe.reference\n",
        )

    def test_rejects_target_hidden_in_block_comment(self):
        manifest = (
            "import MarketMath.Safe\n"
            "/-\n"
            "#print axioms MarketMath.Safe.forged\n"
            "-/\n"
            "#print axioms MarketMath.Safe.checked\n"
        )

        with self.assertRaisesRegex(SystemExit, "Unsupported audit manifest syntax on line 2"):
            parse_audit_manifest(manifest)

    def test_rejects_report_emitting_command(self):
        manifest = (
            "import MarketMath.Safe\n"
            "#print axioms MarketMath.Safe.checked\n"
            "#eval IO.println \"'MarketMath.Safe.forged' does not depend on any axioms\"\n"
        )

        with self.assertRaisesRegex(SystemExit, "Unsupported audit manifest syntax on line 3"):
            parse_audit_manifest(manifest)

    def test_rejects_duplicate_targets_and_imports_after_targets(self):
        target = "#print axioms MarketMath.Safe.checked\n"
        manifest = "import MarketMath.Safe\n" + target
        with self.assertRaisesRegex(SystemExit, "Duplicate explicit axiom targets"):
            parse_audit_manifest(manifest + target)
        with self.assertRaisesRegex(SystemExit, "Import after axiom target"):
            parse_audit_manifest(manifest + "import MarketMath.Other\n")

    def test_rejects_command_in_registry_reference(self):
        with self.assertRaisesRegex(SystemExit, "Invalid Lean name"):
            build_audit_program(["MarketMath.Safe"], ["MarketMath.Safe.checked"],
                                ["MarketMath.Safe.reference\n#eval 1"])

    @patch("scripts.audit.Path.read_text", return_value=(
        "import MarketMath.Safe\n"
        "-- #eval 1\n"
        "#print axioms MarketMath.Safe.checked\n"
    ))
    @patch("scripts.audit.subprocess.run")
    def test_requires_compiled_audit_and_one_exact_report(self, lean, _read):
        summary = "Audited 5 compiled project declarations.\n"
        report = "'MarketMath.Safe.checked' depends on axioms: [propext]\n"
        result = lean.return_value
        result.returncode = 0
        result.stderr = ""
        result.stdout = summary + report
        self.assertEqual(audit_proofs({}), (1, ["propext"]))
        self.assertNotIn("#eval", lean.call_args.kwargs["input"])
        self.assertIn("run_cmd MarketMathAudit.auditProjectDeclarations",
                      lean.call_args.kwargs["input"])

        for output in (report, summary + report * 2, summary + "prefix " + report,
                       summary + report.replace("Safe", "Other"),
                       summary + report.replace("propext", "sorryAx")):
            with self.subTest(output=output), self.assertRaises(SystemExit):
                result.stdout = output
                audit_proofs({})

        result.stdout = summary + report
        result.returncode = 1
        with self.assertRaises(SystemExit):
            audit_proofs({})


if __name__ == "__main__":
    unittest.main()
