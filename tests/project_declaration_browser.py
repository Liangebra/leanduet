"""End-to-end: selected project source -> Lake import -> Lean term -> reading pane."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from threading import Thread
from pathlib import Path

from playwright.sync_api import sync_playwright, expect

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from semantic import extract_project_declaration, trace_project_declaration


def walk_nodes(node):
    yield node
    for child in node.get("children", []):
        yield from walk_nodes(child)

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "tests" / "fixtures" / "project-reader"
sys.path.insert(0, str(ROOT))
from semantic import extract_project_declaration
PORT = 18766
URL = f"http://127.0.0.1:{PORT}"


class NarrativeProvider(BaseHTTPRequestHandler):
    requests = []

    def do_POST(self):
        request = json.loads(self.rfile.read(int(self.headers.get("Content-Length", "0"))))
        self.requests.append(request)
        context = json.loads(request["messages"][1]["content"])
        draft = {
            "title": "Fixture Chinese reading",
            "paragraphs": [{
                "text": "Lean 的实际证明项与选中声明源码支持这一段阅读草稿。",
                "evidence": ["declaration"],
                "grounding": "direct",
            }],
            "limitations": ["这是 AI 草稿；数学叙事忠实度仍需人工审阅。"] + (
                ["部分 Lean 证据存在截断或省略。"] if context["coverage"]["partial"] else []),
        }
        body = json.dumps({"choices": [{"message": {"content": json.dumps(draft, ensure_ascii=False)}}]}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *_args):
        pass

if not shutil.which("lake"):
    raise SystemExit("Lake is required for this browser integration; install the pinned Lean toolchain.")

subprocess.run(["lake", "build"], cwd=PROJECT, check=True, timeout=180)
source_path = PROJECT / "src" / "Sample" / "Core.lean"
source_bytes = source_path.read_bytes()
source_digest = hashlib.sha256(source_bytes).hexdigest()
direct = extract_project_declaration(
    PROJECT, "src/Sample/Core.lean", "Sample.importedIdentity", source_digest,
)
assert direct["declaration"] == "Sample.importedIdentity", direct
assert direct["axioms"] == [], direct["axioms"]
print(f"Direct imported-proof extraction succeeded; axioms={direct['axioms']}", flush=True)
direct_trace = trace_project_declaration(
    PROJECT, "src/Sample/Core.lean", "Sample.importedIdentity",
    source_digest,
)
assert direct_trace["declaration"] == "Sample.importedIdentity", direct_trace
assert direct_trace["tactics"], direct_trace
command_range = direct_trace["declarationRange"]
selected_command = source_bytes[command_range["startByte"]:command_range["endByte"]].decode("utf-8")
assert "theorem importedIdentity " in selected_command, selected_command
assert "exact h" in selected_command, selected_command
assert "theorem importedIdentityViaHelper" not in selected_command, selected_command
assert any("exact h" in tactic.get("syntax", "") for tactic in direct_trace["tactics"]), direct_trace
print(
    "Direct source trace succeeded; "
    f"observations={direct_trace.get('tacticObservationCount')}; "
    f"tactics={[t.get('syntax') for t in direct_trace['tactics']]}",
    flush=True,
)
ai_server = ThreadingHTTPServer(("127.0.0.1", 0), NarrativeProvider)
ai_thread = Thread(target=ai_server.serve_forever, daemon=True)
ai_thread.start()
child_env = os.environ.copy()
child_env["LEANDUET_AI_URL"] = f"http://127.0.0.1:{ai_server.server_port}/v1/chat/completions"
child_env["LEANDUET_AI_MODEL"] = "fixture-narrative-test"
with subprocess.Popen(
    [sys.executable, "server.py", "--port", str(PORT), "--project", str(PROJECT)],
    cwd=ROOT,
    env=child_env,
    stdout=subprocess.DEVNULL,
    stderr=subprocess.DEVNULL,
) as server:
    try:
        for _ in range(100):
            try:
                urllib.request.urlopen(URL, timeout=.5).close()
                break
            except OSError:
                time.sleep(.1)
        else:
            raise RuntimeError("LeanDuet local server did not start")

        with sync_playwright() as playwright:
            browser = playwright.chromium.launch()
            page = browser.new_page(viewport={"width": 1440, "height": 900})
            errors = []
            page.on("pageerror", lambda error: errors.append(str(error)))
            page.goto(URL)
            original_source = page.locator("#lean").input_value()
            page.locator("#openProject").click()
            page.locator("#projectDirectory").set_input_files(str(PROJECT))
            expect(page.locator("#projectName")).to_have_text("project-reader")
            page.locator("#projectFilter").fill("Sample.importedIdentity")
            declaration = page.locator(".projectDeclaration").filter(has_text="Sample.importedIdentity").first
            expect(declaration).to_be_visible()
            declaration.click()
            expect(page.locator("#lean")).to_have_attribute("readonly", "")
            expect(page.locator("#lean")).to_have_value(__import__("re").compile(r"theorem importedIdentity"))
            trace_button = page.locator("#projectDeclarationDetail").get_by_role(
                "button", name="追踪原文件证明步骤 Trace source proof steps"
            )
            with page.expect_response("**/api/project-trace", timeout=360000) as trace_info:
                trace_button.click()
            trace_response = trace_info.value
            if not trace_response.ok:
                raise AssertionError(
                    f"Project trace returned HTTP {trace_response.status}: {trace_response.text()}"
                )
            trace_payload = trace_response.json()
            if not any("exact h" in item.get("syntax", "") for item in trace_payload.get("tactics", [])):
                raise AssertionError(
                    f"Project trace omitted the fixture tactic: {trace_payload}; "
                    f"progress={page.locator('#projectProgress').inner_text()}"
                )
            trace_items = page.locator(".projectTraceItem")
            expect(trace_items).to_have_count(len(trace_payload["tactics"]), timeout=30000)
            summary_texts = page.locator(".projectTraceSummary code").all_text_contents()
            exact_index = next(
                (index for index, text in enumerate(summary_texts) if text.strip() == "exact h"),
                None,
            )
            assert exact_index is not None, summary_texts
            trace_items.nth(exact_index).locator(".projectTraceSummary").click()
            selected_tactic = page.locator("#lean").evaluate("el => el.value.slice(el.selectionStart, el.selectionEnd)")
            assert selected_tactic.strip() == "exact h", selected_tactic
            extract_button = page.locator("#projectDeclarationDetail").get_by_role(
                "button", name="提取 Lean 实际证明结构 Extract elaborated proof structure"
            )
            with page.expect_response("**/api/project-extract", timeout=240000) as response_info:
                extract_button.click()
            response = response_info.value
            if not response.ok:
                raise AssertionError(f"Project extract returned HTTP {response.status}: {response.text()}")
            expect(page.locator("#typedView")).to_be_visible(timeout=30000)
            page.locator("#typedLanguage").select_option("zh")
            expect(page.locator("#typedStatus")).to_contain_text("Lean elaborated", timeout=240000)
            expect(page.locator("#typedNarrative")).to_contain_text("任取 P")
            expect(page.locator("#typedNarrative")).to_contain_text("假设 h")
            expect(page.locator("#typedNarrative")).to_contain_text("传递公理")
            expect(page.locator(".projectAxioms code")).to_have_text("[]")
            expect(page.locator("#typedStatus")).to_contain_text("transitive axioms listed below")
            expect(page.locator("#verifyState")).to_contain_text("Project not checked")
            expect(page.locator("#typedTree .typedNode")).to_have_count(3)
            expect(page.locator("#typedTree .typedEdit")).to_have_count(0)
            expect(page.locator("#projectProofBack")).to_be_visible()
            narrative_button = page.locator("#draftProjectNarrative")
            expect(narrative_button).to_be_visible()
            page.once("dialog", lambda dialog: dialog.accept())
            narrative_button.click()
            expect(page.locator("#typedNarrative .projectNarrativeDraft")).to_contain_text(
                "Fixture Chinese reading", timeout=240000
            )
            expect(page.locator("#typedNarrative .projectNarrativeDraft")).to_contain_text(
                "数学叙事忠实度仍需人工审阅"
            )
            expect(page.locator("#typedStatus")).to_contain_text("证据")
            expect(page.locator("#typedNarrative .projectNarrativeEvidence")).to_have_count(1)
            page.locator("#typedNarrative .projectNarrativeEvidence").click()
            selected_source = page.locator("#lean").evaluate(
                "el => el.value.slice(el.selectionStart, el.selectionEnd)"
            )
            assert "theorem importedIdentity" in selected_source, selected_source
            assert len(NarrativeProvider.requests) == 1
            provider_context = json.loads(NarrativeProvider.requests[0]["messages"][1]["content"])
            assert provider_context["source"]["path"] == "src/Sample/Core.lean"
            selected_source_context = next(
                item["source"] for item in provider_context["evidence"]
                if item["id"] == "declaration"
            )
            assert "theorem importedIdentity" in selected_source_context
            assert "theorem importedIdentityViaHelper" not in selected_source_context
            page.locator("#projectProofBack").click()
            expect(page.locator("#projectView")).to_be_visible()
            # InfoTree can also emit a separate `by` observation with the same
            # reference. Assert the actual leaf tactic and its target, not the
            # number of wrapper observations emitted by this Lean version.
            leaf = page.locator("#projectTracePanel .projectTraceItem").filter(
                has=page.locator(".projectTraceSummary code").filter(has_text=__import__("re").compile(r"^exact h$"))
            )
            expect(leaf).to_have_count(1)
            # The trace panel is rebuilt after proof extraction; reopen the
            # leaf observation before testing the visible navigation button.
            if leaf.get_attribute("open") is None:
                leaf.locator(".projectTraceSummary").click()
            correspondence = leaf.locator(".projectTraceLink")
            expect(correspondence).to_have_count(1)
            expect(correspondence).to_be_visible()
            proof_path = correspondence.get_attribute("data-proof-path")
            assert proof_path == "root/body/body", proof_path
            correspondence.click()
            expect(page.locator("#typedView")).to_be_visible()
            target_node = page.locator("#typedTree .alignmentTarget")
            expect(target_node).to_be_visible()
            assert target_node.get_attribute("data-proof-path") == proof_path
            page.locator("#projectProofBack").click()
            expect(page.locator("#projectView")).to_be_visible()
            expect(page.locator("#lean")).to_have_value(__import__("re").compile(r"theorem importedIdentity"))
            page.locator("#projectFilter").fill("Sample.importedIdentityViaHelper")
            helper_theorem = page.locator(".projectDeclaration").filter(has_text="Sample.importedIdentityViaHelper").first
            helper_theorem.click()
            helper_theorem_detail = page.locator("#projectDeclarationDetail").get_by_role(
                "button", name="提取 Lean 实际证明结构 Extract elaborated proof structure"
            )
            read_chinese = page.locator("#projectDeclarationDetail").get_by_role(
                "button", name="阅读中文证明 Read Chinese proof"
            )
            expect(read_chinese).to_be_visible()
            page.once("dialog", lambda dialog: dialog.dismiss())
            read_chinese.click()
            expect(page.locator("#projectView")).to_be_visible()
            assert len(NarrativeProvider.requests) == 1
            page.once("dialog", lambda dialog: dialog.accept())
            with page.expect_response("**/api/project-narrative", timeout=240000) as second_response:
                read_chinese.click()
            assert second_response.value.ok, second_response.value.text()
            expect(page.locator("#typedView")).to_be_visible()
            expect(page.locator("#typedNarrative .projectNarrativeDraft")).to_be_visible()
            expect(page.locator("#typedNarrative .projectNarrativeDraft")).to_contain_text(
                "Fixture Chinese reading", timeout=30000
            )
            assert len(NarrativeProvider.requests) == 2, len(NarrativeProvider.requests)
            second_context = json.loads(NarrativeProvider.requests[-1]["messages"][1]["content"])
            assert second_context["declaration"] == "Sample.importedIdentityViaHelper", second_context["declaration"]
            expect(page.locator("#typedNarrative .projectReferenceJump")).to_be_visible(timeout=240000)
            page.locator("#typedNarrative .projectReferenceJump").click()
            expect(page.locator("#projectView")).to_be_visible()
            expect(page.locator(".projectDetailName")).to_have_text("Sample.identityLemma")
            expect(page.locator("#lean")).to_have_value(__import__("re").compile(r"theorem identityLemma"))

            # Recover the mathematical role of a tactic-level `have` from its
            # elaborated proof term instead of calling every local binding a let.
            page.locator("#projectFilter").fill("Sample.importedHave")
            have_theorem = page.locator(".projectDeclaration").filter(has_text="Sample.importedHave").first
            have_theorem.click()
            have_extract = page.locator("#projectDeclarationDetail").get_by_role(
                "button", name="提取 Lean 实际证明结构 Extract elaborated proof structure"
            )
            with page.expect_response("**/api/project-extract", timeout=240000) as have_response_info:
                have_extract.click()
            have_response = have_response_info.value
            if not have_response.ok:
                raise AssertionError(
                    f"Project have extraction returned HTTP {have_response.status}: "
                    f"{have_response.text()}"
                )
            have_tree = have_response.json()["tree"]
            encoded_have = [
                node for node in walk_nodes(have_tree)
                if node.get("kind") == "let" and node.get("binder") == "hIntermediate"
            ]
            assert len(encoded_have) == 1, have_tree
            assert encoded_have[0].get("propositionBinding") is True, encoded_have[0]
            assert encoded_have[0].get("encoding") == "letFun", encoded_have[0]
            assert encoded_have[0]["children"][0].get("term") == "h", encoded_have[0]
            assert encoded_have[0]["children"][1].get("term") == "hIntermediate", encoded_have[0]
            expect(page.locator("#typedNarrative")).to_contain_text("中间结论 hIntermediate", timeout=240000)
            expect(page.locator("#typedNarrative")).to_contain_text("P")

            # A data-valued let stays distinct from a proposition-valued have.
            page.locator("#projectProofBack").click()
            page.locator("#projectFilter").fill("Sample.importedDataLet")
            data_theorem = page.locator(".projectDeclaration").filter(has_text="Sample.importedDataLet").first
            data_theorem.click()
            data_extract = page.locator("#projectDeclarationDetail").get_by_role(
                "button", name="提取 Lean 实际证明结构 Extract elaborated proof structure"
            )
            with page.expect_response("**/api/project-extract", timeout=240000) as data_response_info:
                data_extract.click()
            data_response = data_response_info.value
            if not data_response.ok:
                raise AssertionError(
                    f"Project data-let extraction returned HTTP {data_response.status}: "
                    f"{data_response.text()}"
                )
            data_tree = data_response.json()["tree"]
            encoded_data = [
                node for node in walk_nodes(data_tree)
                if node.get("kind") == "let" and node.get("binder") == "value"
            ]
            assert len(encoded_data) == 1, data_tree
            assert encoded_data[0].get("propositionBinding") is False, encoded_data[0]
            expect(page.locator("#typedNarrative")).not_to_contain_text("中间结论 value")

            # An instance binder is a type-class assumption, not a freely
            # chosen mathematical object like an explicit non-Prop binder.
            page.locator("#projectProofBack").click()
            page.locator("#projectFilter").fill("Sample.excludedMiddleUsingDecidable")
            instance_theorem = page.locator(".projectDeclaration").filter(has_text="Sample.excludedMiddleUsingDecidable").first
            instance_theorem.click()
            page.locator("#projectDeclarationDetail").get_by_role(
                "button", name="提取 Lean 实际证明结构 Extract elaborated proof structure"
            ).click()
            expect(page.locator("#typedNarrative")).to_contain_text("采用隐式结构参数", timeout=240000)
            instance_type = page.locator('#typedNarrative math[aria-label="Decidable P"]')
            expect(instance_type).to_have_count(1)
            expect(instance_type.locator("mspace")).to_have_count(1)
            page.locator("#projectProofBack").click()
            expect(page.locator("#projectView")).to_be_visible()
            page.locator("#closeProject").click()
            expect(page.locator("#lean")).to_have_value(original_source)
            assert not errors, errors
            browser.close()
        print("Imported project declaration browser workflow passed")
    finally:
        server.terminate()
        try:
            server.wait(timeout=5)
        except subprocess.TimeoutExpired:
            server.kill()
        ai_server.shutdown()
        ai_thread.join(timeout=5)
        ai_server.server_close()
