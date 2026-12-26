import unittest

from scripts.audit import build_audit_program, parse_audit_manifest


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
            "import MarketMath.Safe\n\n"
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


if __name__ == "__main__":
    unittest.main()
