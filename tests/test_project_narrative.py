"""Evidence boundaries for the optional imported-project Chinese reader."""
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import semantic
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


class ProjectNarrativeContextTests(unittest.TestCase):
    def test_context_is_built_from_selected_source_term_and_info_tree(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = (
                "namespace Topology\n"
                "/-- A comment for the selected theorem. -/\n"
                "theorem compact (h : True) : True := by\n"
                "  exact h\n\n"
                "def unrelatedDefinition := 42\n"
                "theorem unrelated : True := by trivial\n"
                "end Topology\n"
            )
            file = root / "Compact.lean"
            file.write_text(source, encoding="utf-8")
            digest = hashlib.sha256(source.encode()).hexdigest()
            trace = {
                "source": {"path": "Compact.lean", "module": "Compact", "sha256": digest},
                "proofStatus": "lean_checked_with_axioms",
                "axioms": ["propext"],
                "traceStatus": "source_reelaborated",
                "proofSourceMapping": "Lean InfoTree ranges",
                "declarationRange": {
                    "startByte": source.index("/--"),
                    "endByte": source.index("exact h") + len("exact h"),
                },
                "proofTree": {
                    "path": "root", "kind": "apply", "term": "h", "type": "True",
                    "children": [{"path": "root/arg0", "kind": "hypothesis", "term": "h",
                                  "type": "True", "children": []}],
                },
                "tactics": [{
                    "syntax": "exact h", "sourceRange": {
                        "startByte": source.index("exact"),
                        "endByte": source.index("exact") + len("exact h"),
                        "start": {"line": 4, "column": 2},
                        "end": {"line": 4, "column": 9},
                    },
                    "sourceMappingStatus": "mapped_to_original_source",
                    "goalsBefore": [{"target": "True", "localContext": [{"name": "h", "type": "True"}]}],
                    "goalsAfter": [], "referencedDeclarations": [],
                    "referencedLocals": [{"name": "h", "contextIndex": 0}], "opaque": False,
                }],
            }
            with patch("semantic.trace_project_declaration", return_value=trace) as capture:
                context = semantic.project_narrative_context(root, "Compact.lean", "Topology.compact", digest)

        self.assertEqual(context["proofStatus"], "lean_checked_with_axioms")
        self.assertEqual(context["axioms"], ["propext"])
        self.assertEqual({item["id"] for item in context["evidence"]},
                         {"declaration", "term:root", "term:root/arg0", "source:0"})
        declaration = next(item for item in context["evidence"] if item["id"] == "declaration")
        self.assertIn("exact h", declaration["source"])
        self.assertIn("A comment for the selected theorem", declaration["source"])
        self.assertNotIn("unrelated", declaration["source"])
        self.assertNotIn("unrelatedDefinition", declaration["source"])
        self.assertEqual(declaration["source"].splitlines()[-1].strip(), "exact h")
        self.assertEqual(declaration["sourceRange"]["start"]["line"], 2)
        self.assertFalse(context["coverage"]["partial"])
        capture.assert_called_once_with(root, "Compact.lean", "Topology.compact", digest,
                                        include_proof_tree=True)

    def test_missing_command_range_is_rejected_before_provider_request(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = "theorem selected : True := by trivial\ndef unrelated := 1\n"
            (root / "Sample.lean").write_text(source, encoding="utf-8")
            digest = hashlib.sha256(source.encode()).hexdigest()
            trace = {"proofTree": {"path": "root", "kind": "reference"}, "tactics": []}
            with patch("semantic.trace_project_declaration", return_value=trace):
                with self.assertRaisesRegex(ValueError, "mapped command range"):
                    semantic.project_narrative_context(root, "Sample.lean", "selected", digest)

    def test_clipped_proof_term_marks_evidence_partial(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = "theorem selected : True := by trivial\n"
            (root / "Sample.lean").write_text(source, encoding="utf-8")
            digest = hashlib.sha256(source.encode()).hexdigest()
            trace = {"proofTree": {"path": "root", "kind": "reference", "term": "x" * 1000,
                                   "children": []}, "tactics": [],
                     "declarationRange": {"startByte": 0, "endByte": len(source.encode())}}
            with patch("semantic.trace_project_declaration", return_value=trace):
                result = semantic.project_narrative_context(root, "Sample.lean", "selected", digest)
            self.assertTrue(result["coverage"]["proofTermDetailsPartial"])
            self.assertTrue(result["coverage"]["partial"])

    def test_local_context_is_kept_per_node_and_dependencies_are_prioritized(self):
        locals_ = [{"name": "x", "type": f"T{i}", "contextIndex": i} for i in range(20)]
        locals_[19].update({"neededForContext": True, "dependsOnType": [0], "usedInTerm": True})
        root = {"path": "root", "children": [
            {"path": "root/left", "scope": locals_, "referenceType": "P → Q"},
            {"path": "root/right", "scope": [{"name": "x", "contextIndex": 0, "type": "Different"}]},
        ]}
        nodes, truncated = semantic._narrative_term_nodes(root)
        self.assertFalse(truncated)
        left, right = nodes[1], nodes[2]
        self.assertTrue(left["scopePartial"])
        self.assertEqual(left["referenceType"], "P → Q")
        self.assertEqual(left["scope"][-1]["contextIndex"], 19)
        self.assertEqual(left["scope"][-1]["dependsOnType"], [0])
        self.assertEqual(right["scope"][0]["type"], "Different")
        self.assertNotEqual(left["path"], right["path"])

    def test_large_evidence_is_trimmed_and_marked_partial_within_budget(self):
        context = {
            "evidence": [
                {"id": "declaration", "source": "x" * 40000},
                {"id": "term:root", "path": "root", "type": "True"},
                *[{"id": f"term:root/{i}", "path": f"root/{i}", "type": "x" * 800}
                  for i in range(100)],
                *[{"id": f"source:{i}", "syntax": "exact h", "detail": "y" * 1400}
                  for i in range(100)],
            ],
            "coverage": {
                "proofTermNodesIncluded": 101,
                "proofTermNodesTruncated": False,
                "sourceObservationsIncluded": 100,
                "sourceObservationsOmitted": 0,
                "selectedSourceTruncated": True,
                "partial": True,
            },
        }
        bounded = semantic._bound_narrative_context(context)
        serialized = json.dumps(bounded, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        self.assertLessEqual(len(serialized), semantic.MAX_NARRATIVE_CONTEXT_BYTES)
        self.assertTrue(bounded["coverage"]["partial"])
        self.assertGreater(bounded["coverage"]["sourceObservationsOmitted"], 0)
        self.assertIn("term:root", {item["id"] for item in bounded["evidence"]})
        self.assertEqual(bounded["coverage"]["contextBytes"], len(serialized))


class ProjectNarrativeProviderTests(unittest.TestCase):
    def context(self):
        return {
            "schema": 1,
            "declaration": "Topology.compact",
            "source": {"path": "Compact.lean", "module": "Compact", "sha256": "a" * 64,
                       "range": {"startByte": 0, "endByte": 20}},
            "proofStatus": "lean_checked_with_axioms",
            "axioms": ["propext"],
            "coverage": {"partial": False},
            "evidence": [
                {"id": "declaration", "kind": "selected-source", "path": "Compact.lean",
                 "startByte": 0, "endByte": 20,
                 "sourceRange": {"startByte": 0, "endByte": 20,
                                 "start": {"line": 1, "column": 0}, "end": {"line": 1, "column": 20}}},
                {"id": "term:root", "kind": "apply", "path": "root", "reference": "True.intro"},
                {"id": "source:0", "kind": "info-tree", "sourceRange": {"startByte": 50, "endByte": 60,
                                                                          "start": {"line": 3, "column": 2}, "end": {"line": 3, "column": 12}}},
            ],
        }

    def response(self, citation="term:root"):
        draft = {"title": "证明阅读", "paragraphs": [
            {"text": "Lean 证明项应用了已记录的结论。", "evidence": [citation], "grounding": "direct"}
        ], "limitations": ["中文叙事的数学忠实度尚待人工审阅。"]}
        return json.dumps({"choices": [{"message": {"content": json.dumps(draft, ensure_ascii=False)}}]}).encode()

    def test_valid_draft_must_cite_known_evidence_and_returns_navigation_catalog(self):
        with patch.dict(os.environ, {"LEANDUET_AI_URL": "https://example.invalid/v1/chat/completions",
                                     "LEANDUET_AI_MODEL": "test-model"}), \
             patch("server.urllib.request.urlopen", return_value=FakeResponse(self.response())):
            result = server.ai_project_narrative(self.context())
        self.assertEqual(result["paragraphs"][0]["evidence"], ["term:root"])
        self.assertEqual(result["proofStatus"], "lean_checked_with_axioms")
        self.assertIn("propext", result["axioms"])
        catalog = {item["id"]: item for item in result["evidenceCatalog"]}
        self.assertEqual(catalog["source:0"]["sourceRange"]["start"]["line"], 3)
        self.assertEqual(catalog["term:root"]["path"], "root")

    def test_invalid_citation_type_is_rejected_as_a_validation_error(self):
        draft = {"title": "证明阅读", "paragraphs": [
            {"text": "候选", "evidence": [{"id": "term:root"}], "grounding": "direct"}
        ], "limitations": []}
        payload = json.dumps({"choices": [{"message": {"content": json.dumps(draft)}}]}).encode()
        with patch.dict(os.environ, {"LEANDUET_AI_URL": "https://example.invalid/v1/chat/completions",
                                     "LEANDUET_AI_MODEL": "test-model"}), \
             patch("server.urllib.request.urlopen", return_value=FakeResponse(payload)):
            with self.assertRaisesRegex(ValueError, "missing or invalid evidence"):
                server.ai_project_narrative(self.context())

    def test_provider_cannot_create_unobserved_citation_ids(self):
        with patch.dict(os.environ, {"LEANDUET_AI_URL": "https://example.invalid/v1/chat/completions",
                                     "LEANDUET_AI_MODEL": "test-model"}), \
             patch("server.urllib.request.urlopen", return_value=FakeResponse(self.response("term:invented"))):
            with self.assertRaisesRegex(ValueError, "missing or invalid evidence"):
                server.ai_project_narrative(self.context())

    def test_unfinished_proof_status_must_be_disclosed_in_the_draft(self):
        context = self.context()
        context["proofStatus"] = "contains_sorryAx"
        with patch.dict(os.environ, {"LEANDUET_AI_URL": "https://example.invalid/v1/chat/completions",
                                     "LEANDUET_AI_MODEL": "test-model"}), \
             patch("server.urllib.request.urlopen", return_value=FakeResponse(self.response())):
            with self.assertRaisesRegex(ValueError, "unfinished sorryAx status"):
                server.ai_project_narrative(context)

    def test_partial_evidence_requires_a_limitation(self):
        context = self.context()
        context["coverage"] = {"partial": True}
        draft = {"title": "证明阅读", "paragraphs": [
            {"text": "Lean 项记录了一项应用。", "evidence": ["term:root"], "grounding": "direct"}
        ], "limitations": ["尚待人工审阅。"]}
        payload = json.dumps({"choices": [{"message": {"content": json.dumps(draft, ensure_ascii=False)}}]}).encode()
        with patch.dict(os.environ, {"LEANDUET_AI_URL": "https://example.invalid/v1/chat/completions",
                                     "LEANDUET_AI_MODEL": "test-model"}), \
             patch("server.urllib.request.urlopen", return_value=FakeResponse(payload)):
            with self.assertRaisesRegex(ValueError, "evidence is partial"):
                server.ai_project_narrative(context)

    def test_provider_is_not_called_when_ai_is_unconfigured(self):
        with patch.dict(os.environ, {"LEANDUET_AI_URL": "", "LEANDUET_AI_MODEL": ""}), \
             patch("server.urllib.request.urlopen") as request:
            with self.assertRaisesRegex(ValueError, "AI is disabled"):
                server.ai_project_narrative(self.context())
        request.assert_not_called()


if __name__ == "__main__":
    unittest.main()
