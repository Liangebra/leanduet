import hashlib
import json
import os
from pathlib import Path
import tempfile
import threading
import unittest
from http.server import ThreadingHTTPServer
from unittest.mock import patch
import urllib.error
import urllib.request

import semantic
from semantic import extract_project_declaration
from server import Handler


class ImportedDeclarationTests(unittest.TestCase):
    def test_project_source_trace_uses_the_minimal_info_tree_adapter(self):
        adapter = semantic._trace_adapter()
        self.assertIn('elab "#duet_trace ', adapter)
        self.assertNotIn('elab "#duet_extract ', adapter)
        self.assertIn("private partial def collectTacticTrace", adapter)
        self.assertIn("private def traceTacticJson", adapter)
        self.assertIn("private def referencesFromAssignedGoals", adapter)
        self.assertNotIn("meta partial def collectTacticTrace", adapter)
        self.assertNotIn("meta def traceTacticJson", adapter)
        self.assertNotIn("meta def referencesFromAssignedGoals", adapter)

    def test_meta_modifier_is_added_only_for_toolchains_that_support_it(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n", encoding="utf-8")
        self.assertFalse(semantic._project_supports_meta_definitions(self.root))
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
        self.assertTrue(semantic._project_supports_meta_definitions(self.root))
        modern = semantic._trace_adapter(meta_helpers=True)
        self.assertIn("private meta def mergeTermReferences", modern)
        self.assertIn("private meta partial def expressionDeclarations", modern)
        self.assertIn("private meta def referencesFromTerm", modern)
        self.assertIn("private meta partial def collectTermReferences", modern)
        self.assertIn("private meta def traceLocalContext", modern)
        self.assertIn("private meta def traceGoalJson", modern)
        self.assertIn("private meta def traceGoalsJson", modern)
        self.assertIn("private meta def tracePositionJson", modern)
        self.assertIn("private meta def traceRangeJson", modern)
        self.assertIn("private meta partial def countTacticNodes", modern)
        self.assertIn("private meta partial def collectTacticTrace", modern)
        self.assertIn("private meta def traceTacticJson", modern)
        self.assertIn("private meta def referencesFromAssignedGoals", modern)

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.source_path = self.root / "src" / "Topology" / "Compact.lean"
        self.source_path.parent.mkdir(parents=True)
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n", encoding="utf-8")
        self.source = "namespace Topology\ntheorem compact (P : Prop) : P := by exact P\nend Topology\n"
        self.source_path.write_text(self.source, encoding="utf-8")
        self.digest = hashlib.sha256(self.source.encode()).hexdigest()

    def tearDown(self):
        self.temp.cleanup()

    def test_extracts_imported_elaborated_term_and_audits_axioms(self):
        lean_output = "LEANDUET_JSON:{\"schema\":1,\"declaration\":\"Topology.compact\",\"tree\":{\"kind\":\"apply\",\"children\":[]}}\n'Topology.compact' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        with patch("semantic._build_project_module") as build, patch("semantic._run_lean", return_value={"schema": 1, "declaration": "Topology.compact", "tree": {"kind": "apply", "children": []}, "_leanOutput": lean_output}) as run:
            result = extract_project_declaration(self.root, "src/Topology/Compact.lean", "Topology.compact", self.digest)
        self.assertEqual(result["proofStatus"], "lean_checked_with_axioms")
        self.assertEqual(result["axioms"], ["propext", "Classical.choice", "Quot.sound"])
        self.assertTrue(result["axiomPolicy"]["policySatisfied"])
        self.assertEqual(result["source"]["module"], "Topology.Compact")
        self.assertIn("declaration-level only", result["proofSourceMapping"])
        text = run.call_args.args[0]
        self.assertIn("import Topology.Compact", text)
        self.assertIn("#duet_extract_fast Topology.compact", text)
        self.assertIn("#print axioms Topology.compact", text)
        self.assertTrue(run.call_args.kwargs["allow_sorry_output"])
        self.assertEqual(run.call_args.kwargs["timeout_seconds"], 180)
        self.assertEqual(run.call_args.kwargs["max_output_bytes"], 2 * 1024 * 1024)
        build.assert_called_once_with(self.root, "Topology.Compact")

    def test_axiom_free_declaration_uses_leans_explicit_no_axioms_result(self):
        output = (
            "LEANDUET_JSON:{\"schema\":1,\"tree\":{\"kind\":\"hypothesis\",\"children\":[]}}\n"
            "'Topology.compact' does not depend on any axioms\n"
        )
        with patch("semantic._build_project_module"), patch(
            "semantic._run_lean",
            return_value={
                "schema": 1,
                "tree": {"kind": "hypothesis", "children": []},
                "_leanOutput": output,
            },
        ):
            result = extract_project_declaration(
                self.root, "src/Topology/Compact.lean", "Topology.compact", self.digest
            )
        self.assertEqual(result["proofStatus"], "lean_checked_no_axioms")
        self.assertEqual(result["axioms"], [])

    def test_axiom_audit_accepts_root_qualified_names_and_log_prefix(self):
        output = "info: '_root_.Topology.compact' depends on axioms: [propext]\n"
        audits = list(semantic.AXIOM_LINE.finditer(output))
        self.assertEqual(len(audits), 1)
        self.assertEqual(
            semantic._axiom_audit_name(audits[0].group(1)), "Topology.compact"
        )
        self.assertEqual(audits[0].group(2), "propext")

    def test_reports_transitive_sorry_axiom_without_claiming_completed_proof(self):
        output = "LEANDUET_JSON:{\"schema\":1,\"tree\":{\"kind\":\"reference\",\"children\":[]}}\n'Topology.compact' depends on axioms: [sorryAx, propext]\n"
        with patch("semantic._build_project_module"), patch("semantic._run_lean", return_value={"schema": 1, "tree": {"kind": "reference", "children": []}, "_leanOutput": output}):
            result = extract_project_declaration(self.root, "src/Topology/Compact.lean", "Topology.compact", self.digest)
        self.assertEqual(result["proofStatus"], "contains_sorryAx")
        self.assertIn("sorryAx", result["axioms"])

    def test_rejects_source_change_during_lean_inspection(self):
        output = "LEANDUET_JSON:{\"schema\":1,\"tree\":{\"kind\":\"reference\",\"children\":[]}}\n'Topology.compact' depends on axioms: []\n"

        def inspect(*args, **kwargs):
            self.source_path.write_text(self.source + "-- changed during inspection\n", encoding="utf-8")
            return {"schema": 1, "tree": {"kind": "reference", "children": []}, "_leanOutput": output}

        with patch("semantic._build_project_module"), patch("semantic._run_lean", side_effect=inspect):
            with self.assertRaisesRegex(semantic.ProjectSourceMismatch, "changed during Lean inspection"):
                extract_project_declaration(self.root, "src/Topology/Compact.lean", "Topology.compact", self.digest)

    def test_rejects_traversal_and_noncanonical_paths_before_running_lean(self):
        for path in ("../outside.lean", "src//Topology/Compact.lean", "src/./Topology/Compact.lean", "/etc/passwd.lean"):
            with self.subTest(path=path), patch("semantic._run_lean") as run:
                with self.assertRaises(ValueError):
                    extract_project_declaration(self.root, path, "Topology.compact", self.digest)
                run.assert_not_called()

    def test_rejects_symlink_escape(self):
        outside = self.root.parent / (self.root.name + "-outside.lean")
        outside.write_text(self.source, encoding="utf-8")
        try:
            link = self.root / "src" / "Topology" / "Outside.lean"
            link.symlink_to(outside)
            with self.assertRaisesRegex(ValueError, "outside"):
                extract_project_declaration(self.root, "src/Topology/Outside.lean", "Topology.compact", self.digest)
        finally:
            outside.unlink(missing_ok=True)

    def test_rejects_browser_file_hash_mismatch(self):
        with self.assertRaisesRegex(semantic.ProjectSourceMismatch, "does not match"):
            extract_project_declaration(self.root, "src/Topology/Compact.lean", "Topology.compact", "0" * 64)

    def test_stops_before_extraction_when_selected_module_build_fails(self):
        with patch("semantic._build_project_module", side_effect=ValueError("Lake target failed")) as build, patch("semantic._run_lean") as run:
            with self.assertRaisesRegex(ValueError, "Lake target failed"):
                extract_project_declaration(self.root, "src/Topology/Compact.lean", "Topology.compact", self.digest)
        build.assert_called_once()
        run.assert_not_called()

    def test_rejects_command_like_declaration_name(self):
        with self.assertRaisesRegex(ValueError, "fully qualified"):
            extract_project_declaration(self.root, "src/Topology/Compact.lean", "Topology.compact\n#print axioms evil", self.digest)

    def test_qualified_name_must_match_the_selected_file_namespace(self):
        with patch("semantic._run_lean") as run:
            with self.assertRaisesRegex(ValueError, "namespace-qualified"):
                extract_project_declaration(self.root, "src/Topology/Compact.lean", "Other.compact", self.digest)
        run.assert_not_called()

    def test_declaration_scanner_ignores_comments_and_tracks_nested_namespaces(self):
        source = """/- theorem fake : True := by sorry
           /- lemma alsoFake : False := by sorry -/ -/
namespace Outer
namespace Inner
theorem actual : True := True.intro
end Inner
end Outer
"""
        self.assertEqual(semantic._project_declaration_names(source), ["Outer.Inner.actual"])

    def test_private_declarations_remain_unavailable(self):
        source = "private theorem compact : True := True.intro\n"
        self.source_path.write_text(source, encoding="utf-8")
        digest = hashlib.sha256(source.encode()).hexdigest()
        with self.assertRaisesRegex(ValueError, "Private theorem"):
            extract_project_declaration(self.root, "src/Topology/Compact.lean", "compact", digest)

    def test_source_trace_reelaborates_selected_command_in_original_scope_and_remaps_utf8_ranges(self):
        source = "-- 说明\nmodule\npublic import Lean\nnamespace Topology\n/-- Compactness fixture. -/\n theorem compact (hp : True) : True := by\n  exact hp\nend Topology\n"
        self.source_path.write_text(source, encoding="utf-8")
        digest = hashlib.sha256(source.encode()).hexdigest()
        observed = {}

        def run_source(project, parent, transformed, marker):
            observed["source"] = transformed
            start = len(transformed[:transformed.index("exact hp")].encode("utf-8"))
            command_start = len(transformed[:transformed.index("/-- Compactness fixture.")].encode("utf-8"))
            return {
                "schema": 1,
                "declarationRange": {"startByte": command_start, "endByte": start + len("exact hp")},
                "tactics": [{
                    "syntax": "exact hp",
                    "sourceRange": {
                        "startByte": start,
                        "endByte": start + len("exact hp"),
                        "start": {"line": 9, "column": 2},
                        "end": {"line": 9, "column": 10},
                    },
                    "opaque": False,
                    "opaqueRange": None,
                }],
            }

        proof = {"proofStatus": "lean_checked_with_axioms", "axioms": ["propext"]}
        with patch("semantic._build_project_module") as build, \
             patch("semantic._run_project_source", side_effect=run_source), \
             patch("semantic.extract_project_declaration", return_value=proof):
            result = semantic.trace_project_declaration(
                self.root, "src/Topology/Compact.lean", "Topology.compact", digest
            )

        transformed = observed["source"]
        self.assertIn("public import Lean\n\nimport Lean\nnamespace LeanDuetExtract", transformed)
        self.assertNotIn('elab "#duet_extract ', transformed)
        self.assertLess(transformed.index("end LeanDuetExtract"), transformed.index("namespace Topology"))
        self.assertIn("#duet_trace /-- Compactness fixture. -/\n theorem compact", transformed)
        self.assertEqual(result["source"]["sha256"], digest)
        self.assertEqual(result["traceStatus"], "source_reelaborated")
        self.assertEqual(result["proofStatus"], proof["proofStatus"])
        mapped = result["tactics"][0]["sourceRange"]
        expected_start = len(source[:source.index("exact hp")].encode("utf-8"))
        command = result["declarationRange"]
        self.assertEqual(command["startByte"], len(source[:source.index("/--")].encode("utf-8")))
        self.assertEqual(command["endByte"], expected_start + len("exact hp"))
        self.assertEqual(mapped["startByte"], expected_start)
        self.assertEqual(mapped["endByte"], expected_start + len("exact hp"))
        self.assertEqual(mapped["start"], {"line": 7, "column": 2})
        self.assertEqual(result["tactics"][0]["sourceMappingStatus"], "mapped_to_original_source")
        build.assert_called_once_with(self.root, "Topology.Compact")

    def test_reading_batch_correlates_axiom_reports_with_each_declaration(self):
        source = "theorem a : True := trivial\ntheorem b : True := by sorry\n"
        records = [
            {"declaration": name, "tree": {"kind": "reference", "term": name}}
            for name in ("b", "a")
        ]
        output = "'a' does not depend on any axioms\nLEANDUET_FILE_READINGS_BEGIN\n"
        output += "\n".join("LEANDUET_JSON:" + json.dumps(record) for record in records)
        output += "\n'a' does not depend on any axioms\n'b' depends on axioms: [sorryAx]\n"
        with patch("semantic._run_lean", return_value=output) as lean:
            result = semantic.extract_file_readings(source, ["a", "b"])
        self.assertEqual([(row["declaration"], row["axioms"]) for row in result],
                         [("a", []), ("b", ["sorryAx"])])
        lean.assert_called_once()
        self.assertIn("#duet_extract_fast a\n#print axioms a", lean.call_args.args[0])
        self.assertIn("#duet_extract_fast b\n#print axioms b", lean.call_args.args[0])

    def test_declaration_discovery_recognizes_inline_attributes_and_scope_exits(self):
        source = (
            'namespace Outer\nsection Local\n'
            '@[simp] @[deprecated foo (since := "a ] boundary")] theorem inner : True := trivial\n'
            'end Local\n'
            'theorem _root_.different : True := trivial\n'
            'end\n'
            'public theorem outside : True := trivial\n'
        )
        self.assertEqual(
            semantic._project_declaration_names(source), ["Outer.inner", "different", "outside"]
        )

    def test_trace_command_starts_before_attached_attributes_and_doc_comment(self):
        source = (
            'namespace Topology\n/-- Attributed declaration. -/\n'
            '@[stacks 090P "a ] in the label"]\n'
            '@[simp]\nlemma compact : True := by trivial\n'
        )
        [(offset, name)] = semantic._project_declaration_records(source)
        self.assertEqual(name, "Topology.compact")
        self.assertEqual(semantic._trace_command_start(source, offset), source.index("/--"))

    def test_source_trace_rejects_source_changes_during_reelaboration(self):
        digest = hashlib.sha256(self.source.encode()).hexdigest()

        def trace_and_change(project, parent, transformed, marker):
            self.source_path.write_text(self.source + "-- changed\n", encoding="utf-8")
            return {"schema": 1, "tactics": []}

        with patch("semantic._build_project_module"), \
             patch("semantic._run_project_source", side_effect=trace_and_change):
            with self.assertRaisesRegex(semantic.ProjectSourceMismatch, "during Lean source tracing"):
                semantic.trace_project_declaration(
                    self.root, "src/Topology/Compact.lean", "Topology.compact", digest
                )


class ProjectExtractApiTests(unittest.TestCase):
    def post(self, payload, project, endpoint="/api/project-extract"):
        with patch.object(Handler, "project", project):
            with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as httpd:
                thread = threading.Thread(target=httpd.serve_forever, daemon=True)
                thread.start()
                try:
                    host = f"127.0.0.1:{httpd.server_port}"
                    request = urllib.request.Request(
                        f"http://{host}{endpoint}",
                        data=json.dumps(payload).encode("utf-8"),
                        headers={"Content-Type": "application/json", "Origin": f"http://{host}"},
                        method="POST",
                    )
                    try:
                        response = urllib.request.urlopen(request, timeout=5)
                    except urllib.error.HTTPError as error:
                        response = error
                    with response:
                        return response.code, json.loads(response.read().decode("utf-8"))
                finally:
                    httpd.shutdown()
                    thread.join(timeout=5)

    def test_route_uses_only_configured_project_and_returns_tree(self):
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "Compact.lean"
            source = "theorem compact : True := by trivial\n"
            file.write_text(source, encoding="utf-8")
            payload = {"path": "Compact.lean", "declaration": "compact", "sha256": hashlib.sha256(source.encode()).hexdigest()}
            expected = {"schema": 1, "tree": {"kind": "reference", "children": []}, "axioms": [], "proofStatus": "lean_checked_no_axioms"}
            with patch("semantic.extract_project_declaration", return_value=expected) as extract:
                status, body = self.post(payload, Path(directory))
            self.assertEqual(status, 200)
            self.assertEqual(body, expected)
            extract.assert_called_once_with(Path(directory), "Compact.lean", "compact", payload["sha256"])

    def test_route_explains_that_project_backend_is_required(self):
        status, body = self.post({"path": "Compact.lean", "declaration": "compact", "sha256": "0" * 64}, None)
        self.assertEqual(status, 400)
        self.assertIn("--project", body["error"])

    def test_route_returns_conflict_for_project_file_mismatch(self):
        error = semantic.ProjectSourceMismatch("selected file does not match local project")
        with patch("semantic.extract_project_declaration", side_effect=error):
            status, body = self.post({"path": "Compact.lean", "declaration": "compact", "sha256": "0" * 64}, Path("."))
        self.assertEqual(status, 409)
        self.assertIn("does not match", body["error"])

    def test_trace_route_uses_configured_project_backend(self):
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "Compact.lean"
            source = "theorem compact : True := by trivial\n"
            file.write_text(source, encoding="utf-8")
            payload = {"path": "Compact.lean", "declaration": "compact", "sha256": hashlib.sha256(source.encode()).hexdigest()}
            expected = {"schema": 1, "tactics": [], "traceStatus": "source_reelaborated"}
            with patch("semantic.trace_project_declaration", return_value=expected) as trace:
                status, body = self.post(payload, Path(directory), "/api/project-trace")
            self.assertEqual(status, 200)
            self.assertEqual(body, expected)
            trace.assert_called_once_with(Path(directory), "Compact.lean", "compact", payload["sha256"])

    def test_project_narrative_route_uses_lean_evidence_then_configured_ai(self):
        payload = {"path": "Compact.lean", "declaration": "compact", "sha256": "a" * 64}
        context = {"schema": 1, "evidence": [{"id": "term:root"}]}
        expected = {"schema": 1, "paragraphs": [], "proofStatus": "lean_checked_no_axioms"}
        project = Path("/configured/project")
        with patch.dict(os.environ, {"LEANDUET_AI_URL": "http://127.0.0.1:1/v1/chat/completions",
                                     "LEANDUET_AI_MODEL": "fixture"}), \
             patch("semantic.project_narrative_context", return_value=context) as evidence, \
             patch("server.ai_project_narrative", return_value=expected) as completion:
            status, body = self.post(payload, project, "/api/project-narrative")
        self.assertEqual(status, 200)
        self.assertEqual(body, expected)
        evidence.assert_called_once_with(project, "Compact.lean", "compact", payload["sha256"])
        completion.assert_called_once_with(context)

    def test_project_narrative_route_rejects_unconfigured_ai_before_building(self):
        payload = {"path": "Compact.lean", "declaration": "compact", "sha256": "a" * 64}
        with patch.dict(os.environ, {"LEANDUET_AI_URL": "", "LEANDUET_AI_MODEL": ""}), \
             patch("semantic.project_narrative_context") as evidence:
            status, body = self.post(payload, Path("/configured/project"), "/api/project-narrative")
        self.assertEqual(status, 400)
        self.assertIn("AI is disabled", body["error"])
        evidence.assert_not_called()


if __name__ == "__main__":
    unittest.main()
