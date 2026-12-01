"""Trial reporting keeps provider output and Lean verification separate."""
import base64
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import translation_trial as trial


class TranslationTrialTests(unittest.TestCase):
    def test_generation_does_not_execute_candidate(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "proof.md"
            source.write_text("证明：任取命题 P。", encoding="utf-8")
            output = root / "trial.json"
            candidate = "theorem example_id : True := by trivial"
            response = {"candidateSource": candidate, "readyToLoad": True,
                        "declarations": [{"name": "example_id"}]}
            with patch.object(trial, "provider_info", return_value={"model": "fixture"}), \
                 patch.object(trial, "discourse", return_value={}), \
                 patch.object(trial.server, "ai_formalize_math_document", return_value=response), \
                 patch.object(trial.server, "check_source_with_axioms") as check:
                result = trial.author_trial(source, None, output)
            check.assert_not_called()
            self.assertEqual(result["candidateSha256"], trial.digest(candidate))
            self.assertEqual(result["fidelityStatus"], "unreviewed")
            self.assertIsNone(result["manualReview"]["proofRoute"])
            with patch.object(trial.server, "check_source_with_axioms",
                              return_value={"status": "passed"}) as check, \
                 patch.object(trial.fidelity, "audit_source", return_value={"status": "observed"}) as audit:
                checked = trial.verify_trial(output, root / "verification.json", None)
            check.assert_called_once_with(candidate, ["example_id"], None)
            self.assertEqual(checked["fidelityStatus"], "unreviewed")
            audit.assert_called_once_with(candidate, ["example_id"], None)
            self.assertEqual(checked["kernelFidelityEvidence"]["status"], "observed")
            with patch.object(trial.server, "check_source_with_axioms",
                              return_value={"status": "passed"}), \
                 patch.object(trial.fidelity, "audit_source", return_value={"status": "observed"}), \
                 patch.object(trial.fidelity, "route_observations", return_value={"observations": []}) as route, \
                 patch.object(trial.fidelity, "compare_statement",
                              return_value={"status": "not_definitionally_equal"}) as compare:
                independent = trial.verify_trial(
                    output, root / "independent.json", None, candidate_name="example_id",
                    reference_name="True.intro", required_references=["ExpectedLemma"],
                    forbidden_references=["Shortcut"])
            route.assert_called_once_with({"status": "observed"}, required=["ExpectedLemma"], forbidden=["Shortcut"])
            compare.assert_called_once_with(candidate, "example_id", "True.intro", None)
            self.assertEqual(independent["statementComparison"]["status"], "not_definitionally_equal")
            self.assertEqual(independent["fidelityStatus"], "unreviewed")
            with self.assertRaisesRegex(ValueError, "outside the generated"):
                trial.verify_trial(output, root / "self.json", None,
                                   candidate_name="example_id", reference_name="example_id")

    def test_invalid_provider_response_is_preserved_without_execution(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "proof.md"
            source.write_text("证明。", encoding="utf-8")
            output = root / "failed.json"
            raw = b"{not valid JSON}"
            def fail(*args, capture_response=None, **kwargs):
                capture_response(raw)
                raise ValueError("malformed result")
            with patch.object(trial, "provider_info", return_value={"model": "fixture"}), \
                 patch.object(trial, "discourse", return_value={}), \
                 patch.object(trial.server, "ai_formalize_math_document", side_effect=fail), \
                 patch.object(trial.server, "check_source_with_axioms") as check:
                with self.assertRaises(ValueError):
                    trial.author_trial(source, None, output)
            check.assert_not_called()
            report = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(report["generationStatus"], "failed")
            self.assertEqual(base64.b64decode(report["providerResponse"]["data"]), raw)
            self.assertEqual(report["fidelityStatus"], "unreviewed")
            self.assertNotIn("candidateSha256", report)

    def test_changed_candidate_is_not_accepted_as_original_trial(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            report = root / "trial.json"
            trial.write_new(report, {"schema": 1, "kind": "prose-to-lean",
                                    "source": "原文", "sourceSha256": trial.digest("原文"),
                                    "candidateSha256": trial.digest("original"),
                                    "result": {"candidateSource": "changed"}})
            with patch.object(trial.server, "check_source_with_axioms") as check:
                with self.assertRaisesRegex(ValueError, "changed"):
                    trial.verify_trial(report, root / "verification.json", None)
            check.assert_not_called()


if __name__ == "__main__":
    unittest.main()
