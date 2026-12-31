"""Source-linked free-prose formalization boundaries."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import server


class FakeResponse:
    def __init__(self, payload):
        self.payload = payload

    def __enter__(self):
        return self

    def __exit__(self, *_args):
        return False

    def read(self, _limit=-1):
        return self.payload


class MathFormalizationTests(unittest.TestCase):
    @staticmethod
    def utf16_slice(source, start, end):
        encoded = source.encode("utf-16-le")
        return encoded[start * 2:end * 2].decode("utf-16-le")

    def setup_document(self, source="📐\n\n**证明** 设 $x$。"):
        start = len("📐\n\n".encode("utf-16-le")) // 2
        end = len(source.encode("utf-16-le")) // 2
        discourse = {
            "format": "leanduet.math-discourse-candidates", "version": 1,
            "nodes": [{"kind": "prose", "sourceRange": {"start": start, "end": end},
                       "text": self.utf16_slice(source, start, end),
                       "acts": [{"kind": "introduce_object", "marker": "设"}],
                       "formulas": [{"latex": "x", "status": "expression_candidate", "leanCandidate": "x"}]}],
        }
        source_id = f"source:{start}:{end}"
        lean_source = "theorem candidate : True := by\n  trivial\n"
        draft = {
            "schema": 1, "title": "证明候选", "leanSource": lean_source,
            "declarations": [{"name": "candidate", "sourceNodeIds": [source_id]}],
            "steps": [{"id": "step-1", "sourceNodeIds": [source_id], "role": "proof",
                       "mathematicalExplanation": "Lean 候选由一个可检查的构造项完成。",
                       "leanRange": {"startByte": 0, "endByte": len(lean_source.encode("utf-8"))}}],
            "unresolved": [],
        }
        return source, discourse, source_id, draft

    def provider_response(self, draft):
        content = json.dumps(draft, ensure_ascii=False)
        return FakeResponse(json.dumps({"choices": [{"message": {"content": content}}]}).encode())

    def generate(self, source, discourse, draft):
        env = {"LEANDUET_AI_URL": "https://example.invalid/v1/chat/completions",
               "LEANDUET_AI_MODEL": "test-model"}
        with patch.dict(os.environ, env), \
             patch("server.urllib.request.urlopen", return_value=self.provider_response(draft)) as request:
            result = server.ai_formalize_math_document(source, discourse)
        return result, request

    def test_environment_hints_exclude_paths_and_remote_urls(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n", encoding="utf-8")
            (root / "lake-manifest.json").write_text(json.dumps({"packages": [
                {"name": "mathlib", "rev": "a" * 40, "url": "https://private.example/repo"},
                {"name": "local", "dir": "/private/location"},
                {"name": "bad name", "rev": "not a hash"},
            ]}), encoding="utf-8")
            info = server._formalization_environment(root)
        self.assertEqual(info["toolchain"], "leanprover/lean4:v4.19.0")
        self.assertEqual(info["dependencies"], [{"name": "mathlib", "revision": "a" * 40}, {"name": "local"}])
        self.assertNotIn("private", json.dumps(info))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lean-toolchain").write_text("/private/local/lean", encoding="utf-8")
            self.assertIsNone(server._formalization_environment(root)["toolchain"])

    def test_candidate_is_source_linked_and_generation_does_not_execute_lean(self):
        source, discourse, source_id, draft = self.setup_document()
        with patch("server.check_source") as check, patch("server.semantic._run_lean") as run_lean:
            result, request = self.generate(source, discourse, draft)
        self.assertTrue(result["completeSourceCoverage"])
        self.assertTrue(result["readyToLoad"])
        self.assertEqual(result["steps"][0]["sourceNodeIds"], [source_id])
        self.assertEqual(result["steps"][0]["leanExcerpt"], draft["leanSource"])
        self.assertEqual(result["verification"]["status"], "not_checked")
        self.assertEqual(result["screening"]["status"], "not_checked")
        check.assert_not_called()
        run_lean.assert_not_called()
        payload = json.loads(request.call_args.args[0].data.decode("utf-8"))
        self.assertIn("untrusted data", payload["messages"][0]["content"])
        self.assertIn(source_id, payload["messages"][1]["content"])
        self.assertEqual(json.loads(payload["messages"][1]["content"])["leanEnvironment"]["kind"], "bundled-toolchain")

    def test_exact_excerpt_resolves_utf8_ranges_without_model_byte_counting(self):
        source, discourse, _, draft = self.setup_document()
        prefix = "-- 数学证明 α → β\n"
        code = "theorem candidate : True := by\n  trivial\n"
        draft["leanSource"] = prefix + code
        step = draft["steps"][0]
        step.pop("leanRange")
        step["leanExcerpt"] = code
        validated = server._validate_math_formalization(draft, server._math_source_catalog(source, discourse))
        self.assertEqual(validated["steps"][0]["leanRange"], {
            "startByte": len(prefix.encode("utf-8")),
            "endByte": len((prefix + code).encode("utf-8")),
        })
        self.assertEqual(validated["steps"][0]["leanExcerpt"], code)

    def test_repeated_excerpt_requires_disambiguation(self):
        source, discourse, _, draft = self.setup_document()
        draft["leanSource"] = "-- trivial\n" + draft["leanSource"]
        step = draft["steps"][0]
        step.pop("leanRange")
        step["leanExcerpt"] = "trivial"
        with self.assertRaisesRegex(ValueError, "excerpt is ambiguous"):
            server._validate_math_formalization(draft, server._math_source_catalog(source, discourse))

    def test_excerpt_cannot_point_to_nonexistent_or_disagreeing_code(self):
        source, discourse, _, draft = self.setup_document()
        step = draft["steps"][0]
        step["leanExcerpt"] = "not in source"
        catalog = server._math_source_catalog(source, discourse)
        with self.assertRaisesRegex(ValueError, "disagrees"):
            server._validate_math_formalization(draft, catalog)
        step.pop("leanRange")
        with self.assertRaisesRegex(ValueError, "not present"):
            server._validate_math_formalization(draft, catalog)

    def test_honest_all_unresolved_response_returns_no_candidate_without_losing_source(self):
        source, discourse, source_id, draft = self.setup_document("📐\n\n**证明** 需要更完整的上下文和数学推理。")
        draft.update({"leanSource": "", "declarations": [], "steps": [],
                      "unresolved": [{"sourceNodeId": source_id,
                                      "reason": "仅凭当前原文无法确定所需的定义和中间引理。"}]})
        with patch("server.check_source") as check, patch("server.semantic._run_lean") as run_lean:
            result, _request = self.generate(source, discourse, draft)
        self.assertEqual(result["candidateSource"], "")
        self.assertEqual(result["steps"], [])
        self.assertEqual(result["declarations"], [])
        self.assertFalse(result["completeSourceCoverage"])
        self.assertTrue(result["allSourceSpansAccounted"])
        self.assertFalse(result["readyToLoad"])
        self.assertEqual(result["screening"]["status"], "no_candidate")
        self.assertEqual(result["unresolved"][0]["sourceNodeId"], source_id)
        check.assert_not_called()
        run_lean.assert_not_called()

    def test_no_candidate_must_account_for_every_mathematical_source_span(self):
        source, discourse, _source_id, draft = self.setup_document()
        draft.update({"leanSource": "", "declarations": [], "steps": [], "unresolved": []})
        with self.assertRaisesRegex(ValueError, "must account for every non-heading source span"):
            server._validate_math_formalization(draft, server._math_source_catalog(source, discourse))

    def test_unresolved_prose_is_retained_and_marks_translation_incomplete(self):
        source, discourse, source_id, draft = self.setup_document("📐\n\n**证明** 设 $x$。还需要证明某个性质。")
        first_end = len(source[:source.index("还需要")].encode("utf-16-le")) // 2
        second_start = first_end
        second_end = len(source.encode("utf-16-le")) // 2
        first_start = discourse["nodes"][0]["sourceRange"]["start"]
        discourse["nodes"][0]["sourceRange"]["end"] = first_end
        discourse["nodes"][0]["text"] = self.utf16_slice(source, first_start, first_end)
        discourse["nodes"].append({"kind": "prose", "sourceRange": {"start": second_start, "end": second_end},
                                   "text": self.utf16_slice(source, second_start, second_end), "acts": [], "formulas": []})
        source_id = f"source:{first_start}:{first_end}"
        second_id = f"source:{second_start}:{second_end}"
        draft["declarations"] = [{"name": "candidate", "sourceNodeIds": [source_id]}]
        draft["steps"][0]["sourceNodeIds"] = [source_id]
        draft["unresolved"] = [{"sourceNodeId": second_id, "reason": "省略的数学推理需要澄清。"}]
        result, _request = self.generate(source, discourse, draft)
        self.assertFalse(result["completeSourceCoverage"])
        self.assertTrue(result["readyToLoad"])
        self.assertEqual(result["unresolved"][0]["sourceNodeId"], second_id)

    def test_non_heading_source_spans_must_not_disappear(self):
        source, discourse, _source_id, draft = self.setup_document()
        draft["steps"][0]["sourceNodeIds"] = []
        with self.assertRaisesRegex(ValueError, "step cites a missing"):
            server._validate_math_formalization(draft, server._math_source_catalog(source, discourse))

    def test_forged_or_stale_utf16_source_ranges_are_rejected(self):
        source, discourse, _source_id, _draft = self.setup_document()
        discourse["nodes"][0]["sourceRange"]["start"] += 1
        with self.assertRaisesRegex(ValueError, "splits a Unicode character|ordered, nonempty|no longer matches"):
            server._math_source_catalog(source, discourse)

    def test_unknown_citation_is_rejected_before_provider_output_is_used(self):
        source, discourse, _source_id, draft = self.setup_document()
        draft["steps"][0]["sourceNodeIds"] = ["source:1:2"]
        catalog = server._math_source_catalog(source, discourse)
        with self.assertRaisesRegex(ValueError, "missing or invalid source node"):
            server._validate_math_formalization(draft, catalog)

    def test_axiom_audit_names_cannot_be_linked_only_to_unformalized_spans(self):
        source, discourse, source_id, draft = self.setup_document()
        heading_id = "source:0:2"
        discourse["nodes"].insert(0, {
            "kind": "heading", "sourceRange": {"start": 0, "end": 2}, "text": "📐",
            "acts": [], "formulas": [],
        })
        draft["declarations"][0]["sourceNodeIds"] = [heading_id]
        catalog = server._math_source_catalog(source, discourse)
        self.assertIn(source_id, {node["id"] for node in catalog})
        with self.assertRaisesRegex(ValueError, "must cite source spans represented by Lean candidate steps"):
            server._validate_math_formalization(draft, catalog)

    def test_axiom_audit_list_must_cover_every_named_theorem_and_lemma(self):
        source, discourse, source_id, draft = self.setup_document()
        draft["leanSource"] += "\nlemma helper : True := by\n  trivial\n"
        draft["steps"][0]["leanRange"]["endByte"] = len(draft["leanSource"].encode("utf-8"))
        catalog = server._math_source_catalog(source, discourse)
        with self.assertRaisesRegex(ValueError, "must exactly match every named theorem and lemma"):
            server._validate_math_formalization(draft, catalog)

        draft["declarations"].append({"name": "helper", "sourceNodeIds": [source_id]})
        validated = server._validate_math_formalization(draft, catalog)
        self.assertEqual([item["name"] for item in validated["declarations"]], ["candidate", "helper"])

    def test_static_screen_rejects_explicit_holes_and_axiom_declarations(self):
        for code in ("axiom invented : True\ntheorem candidate : True := invented\n",
                     "theorem candidate : True := by\n  sorry\n"):
            with self.subTest(code=code):
                result = server._screen_math_formalization(code)
                self.assertEqual(result["status"], "rejected")

    def test_user_requested_lean_check_reports_transitive_axioms(self):
        output = (
            "LEANDUET_FORMALIZATION_AXIOM_AUDIT\n"
            "info: _root_.candidate depends on axioms: [propext, Classical.choice]\n"
        )
        with patch("server.check_source", return_value={"status": "passed", "output": "ok"}) as check, \
             patch("server.semantic._run_lean", return_value=output) as run_lean:
            result = server.check_source_with_axioms("theorem candidate : True := by trivial", ["candidate"])
        self.assertEqual(result["status"], "passed_with_axioms")
        self.assertEqual(result["axioms"], ["Classical.choice", "propext"])
        check.assert_called_once_with("theorem candidate : True := by trivial", None, timeout_seconds=90)
        run_lean.assert_called_once()

    def test_user_requested_check_discloses_transitive_sorry_axiom(self):
        with patch("server.check_source", return_value={"status": "passed", "output": "ok"}), \
             patch("server.semantic._run_lean", return_value=(
                 "LEANDUET_FORMALIZATION_AXIOM_AUDIT\n"
                 "info: _root_.candidate depends on axioms: [sorryAx]\n")):
            result = server.check_source_with_axioms("theorem candidate : True := by trivial", ["candidate"])
        self.assertEqual(result["status"], "passed_with_sorryAx")
        self.assertEqual(result["axioms"], ["sorryAx"])

    def test_failed_explicit_lean_check_does_not_run_axiom_audit(self):
        with patch("server.check_source", return_value={"status": "failed", "output": "unknown identifier"}), \
             patch("server.semantic._run_lean") as run_lean:
            result = server.check_source_with_axioms("theorem candidate : True := by exact unknownName", ["candidate"])
        self.assertEqual(result["status"], "failed")
        run_lean.assert_not_called()


class AxiomEvidencePolicyTests(unittest.TestCase):
    def audit(self, output, names=None):
        with patch("server.check_source", return_value={"status": "passed", "output": "ok"}), \
             patch("server.semantic._run_lean", return_value=output):
            return server.check_source_with_axioms("theorem candidate : True := True.intro", names or ["candidate"])

    def test_classical_foundation_and_custom_axiom_are_distinct(self):
        result = self.audit("LEANDUET_FORMALIZATION_AXIOM_AUDIT\n"
                            "candidate depends on axioms: [Classical.choice, megatheorem]\n")
        self.assertEqual(result["status"], "passed_with_axioms")
        self.assertEqual(result["axiomPolicy"]["status"], "additional_axioms")
        self.assertEqual(result["axiomPolicy"]["additionalAxioms"], ["megatheorem"])
        self.assertFalse(result["axiomPolicy"]["policySatisfied"])
        self.assertIsNone(result["auditEvidence"]["environmentFingerprint"])
        self.assertEqual(len(result["auditEvidence"]["sourceSha256"]), 64)

    def test_default_foundation_is_not_axiom_free(self):
        result = self.audit("LEANDUET_FORMALIZATION_AXIOM_AUDIT\n"
                            "candidate depends on axioms: [propext, Quot.sound]\n")
        self.assertTrue(result["axiomPolicy"]["policySatisfied"])
        self.assertEqual(result["status"], "passed_with_axioms")

    def test_preexisting_print_cannot_fill_missing_audit(self):
        result = self.audit("candidate does not depend on any axioms\n"
                            "LEANDUET_FORMALIZATION_AXIOM_AUDIT\n")
        self.assertEqual(result["status"], "audit_failed")
        self.assertFalse(result["axiomPolicy"]["policySatisfied"])

    def test_duplicate_native_audit_is_not_accepted(self):
        result = self.audit("LEANDUET_FORMALIZATION_AXIOM_AUDIT\n"
                            "candidate does not depend on any axioms\n"
                            "candidate does not depend on any axioms\n")
        self.assertEqual(result["status"], "audit_failed")
        self.assertFalse(result["auditEvidence"]["complete"])

    def test_sorry_is_never_allowed_by_policy(self):
        result = self.audit("LEANDUET_FORMALIZATION_AXIOM_AUDIT\n"
                            "candidate depends on axioms: [sorryAx]\n")
        self.assertEqual(result["axiomPolicy"]["status"], "unfinished")
        self.assertFalse(result["axiomPolicy"]["policySatisfied"])


class EnvironmentConfigurationTests(unittest.TestCase):
    def test_configuration_digest_detects_lockfile_and_runtime_changes(self):
        semantic = server.semantic
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.19.0")
            (root / "lake-manifest.json").write_text('{"packages":[]}')
            with patch.object(semantic, "_runtime_lean_version", return_value="Lean (version 4.19.0)"):
                first = semantic.environment_configuration(root)
                second = semantic.environment_configuration(root)
                stable = semantic.compare_environment_configuration(first, second)
                self.assertEqual(stable["status"], "stable_observed_configuration")
                self.assertEqual(len(stable["configurationFingerprint"]), 64)
                self.assertFalse(stable["dependencyClosureVerified"])
                self.assertIsNone(stable["environmentFingerprint"])
                (root / "lake-manifest.json").write_text('{"packages":[{"name":"Mathlib","rev":"new"}]}')
                changed = semantic.environment_configuration(root)
                result = semantic.compare_environment_configuration(first, changed)
                self.assertEqual(result["status"], "changed")
                self.assertEqual(result["changedInputs"], ["file:lake-manifest.json"])
                self.assertIsNone(result["configurationFingerprint"])
            with patch.object(semantic, "_runtime_lean_version", return_value="Lean (version 4.20.0)"):
                self.assertEqual(semantic.compare_environment_configuration(
                    changed, semantic.environment_configuration(root))["status"], "changed")

    def test_runtime_resolution_precedes_configuration_snapshot(self):
        semantic = server.semantic
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            def resolve(*args, **kwargs):
                (root / "lake-manifest.json").write_text('{"packages":[]}')
                return "Lean (version 4.19.0)"
            with patch.object(semantic, "_runtime_lean_version", side_effect=resolve):
                first = semantic.environment_configuration(root)
                second = semantic.environment_configuration(root)
            self.assertEqual(first["files"]["lake-manifest.json"]["status"], "observed")
            self.assertEqual(semantic.compare_environment_configuration(first, second)["status"],
                             "stable_observed_configuration")

    def test_missing_runtime_does_not_produce_fingerprint(self):
        semantic = server.semantic
        with tempfile.TemporaryDirectory() as folder, \
             patch.object(semantic, "_runtime_lean_version", return_value=None):
            snapshot = semantic.environment_configuration(Path(folder))
        result = semantic.compare_environment_configuration(snapshot, snapshot)
        self.assertEqual(result["status"], "incomplete_observation")
        self.assertIsNone(result["configurationFingerprint"])

    def test_configuration_change_invalidates_completed_axiom_audit(self):
        semantic = server.semantic
        with tempfile.TemporaryDirectory() as folder, \
             patch.object(semantic, "_runtime_lean_version", side_effect=[
                 "Lean (version 4.19.0)", "Lean (version 4.20.0)"]), \
             patch("server.check_source", return_value={"status": "passed", "output": "ok"}), \
             patch("server.semantic._run_lean", return_value=(
                 "LEANDUET_FORMALIZATION_AXIOM_AUDIT\n"
                 "candidate does not depend on any axioms\n")):
            result = server.check_source_with_axioms("theorem candidate : True := True.intro",
                                                      ["candidate"], Path(folder))
        self.assertEqual(result["status"], "audit_failed")
        self.assertFalse(result["axiomPolicy"]["policySatisfied"])
        self.assertFalse(result["auditEvidence"]["complete"])
        self.assertEqual(result["auditEvidence"]["environmentConfiguration"]["status"], "changed")

    def test_search_path_values_not_exposed(self):
        semantic = server.semantic
        with tempfile.TemporaryDirectory() as folder, \
             patch.object(semantic, "_runtime_lean_version", return_value="Lean (version 4.19.0)"), \
             patch.dict(os.environ, {"LEAN_PATH": "/private/example"}):
            snapshot = semantic.environment_configuration(Path(folder))
        self.assertNotIn("/private/example", json.dumps(snapshot))
        self.assertEqual(len(snapshot["environmentVariableDigests"]["LEAN_PATH"]), 64)


if __name__ == "__main__":
    unittest.main()
