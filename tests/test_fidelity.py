import json
import unittest
from unittest.mock import patch

from scripts import fidelity


def row(name, refs, truncated=False):
    return {"schema": 1, "declaration": name, "statement": "True",
            "statementEvidence": {"references": [{"name": "True", "kind": "other"}], "truncated": False},
            "proofEvidence": {"references": [{"name": ref, "kind": "theorem"} for ref in refs],
                              "truncated": truncated}}


class FidelityTests(unittest.TestCase):
    def test_observations_come_from_lean_not_model_source_labels(self):
        observed = row("candidate", ["knownShortcut"])
        output = "info: LEANDUET_FIDELITY_JSON:" + json.dumps(observed)
        with patch("scripts.fidelity.semantic._run_lean", return_value=output):
            audit = fidelity.audit_source("theorem candidate : True := knownShortcut", ["candidate"])
        result = fidelity.route_observations(audit, required=["Alexander"], forbidden=["knownShortcut"])
        self.assertEqual([item["state"] for item in result["observations"]],
                         ["expected_reference_not_observed", "unexpected_reference_observed"])
        self.assertEqual(result["fidelityStatus"], "unreviewed")

    def test_statement_comparison_cannot_use_candidate_as_reference(self):
        with patch("scripts.fidelity.semantic._run_lean") as run:
            with self.assertRaisesRegex(ValueError, "independent"):
                fidelity.compare_statement("theorem candidate : True := True.intro", "candidate", "candidate")
            run.assert_not_called()

    def test_truncation_never_proves_absence(self):
        result = fidelity.route_observations({"declarations": [row("candidate", [], True)]},
                                             forbidden=["shortcut"])
        self.assertEqual(result["observations"][0]["state"], "unknown_due_to_truncation")

    def test_incomplete_or_missing_records_are_rejected(self):
        with patch("scripts.fidelity.semantic._run_lean", return_value="") as run:
            with self.assertRaisesRegex(ValueError, "Incomplete"):
                fidelity.audit_source("theorem candidate : True := by sorry", ["candidate"])
            run.assert_not_called()
            with self.assertRaisesRegex(ValueError, "exactly one"):
                fidelity.audit_source("theorem candidate : True := True.intro", ["candidate"])


if __name__ == "__main__":
    unittest.main()
