"""Exercise the authoring UI, configured-provider route, and real Lean check."""
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import urllib.request

from playwright.sync_api import sync_playwright, expect

ROOT = Path(__file__).resolve().parents[1]
TYCHONOFF_DOCUMENT = (ROOT / "research/tychonoff/TychonoffAlexander.md").read_text(encoding="utf-8")
DOCUMENT = (
    "## 命题\n\n"
    "**定理** 对任意命题 $P$，$P\\to P$。\n\n"
    "**证明** 假设 $P$，则 $P$，从而 $P\\to P$。"
)
LEAN_OK = "theorem identity_implication (P : Prop) : P -> P := by\n  intro h\n  exact h\n"
LEAN_BAD = "theorem identity_implication (P : Prop) : P -> P := by\n  exact unknownName\n"


class ProviderHandler(BaseHTTPRequestHandler):
    request_count = 0

    def do_POST(self):
        ProviderHandler.request_count += 1
        request_number = ProviderHandler.request_count
        size = int(self.headers.get("Content-Length", "0"))
        request = json.loads(self.rfile.read(size).decode("utf-8"))
        context = json.loads(request["messages"][1]["content"])
        nodes = context["sourceNodes"]
        cited = [node["id"] for node in nodes if node["kind"] != "heading"]
        if request_number == 3:
            # Exercise the honest failure path on the independent Alexander proof.
            # The fake provider responds by request order, never by theorem name.
            draft = {
                "schema": 1, "title": "Tychonoff 证明：保留原文",
                "leanSource": "", "declarations": [], "steps": [],
                "unresolved": [{"sourceNodeId": node_id,
                                "reason": "这段依赖尚未展开的拓扑论证，当前不能据此生成可验证 Lean 项。"}
                               for node_id in cited],
            }
        else:
            code = LEAN_BAD if request_number == 2 else LEAN_OK
            draft = {
                "schema": 1,
                "title": "命题恒等蕴含",
                "leanSource": code,
                "declarations": [{"name": "identity_implication", "sourceNodeIds": cited}],
                "steps": [{
                    "id": "implication",
                    "sourceNodeIds": cited,
                    "role": "proof",
                    "mathematicalExplanation": "任取命题 P；在假设 P 下，直接取该假设即可得到 P。",
                    "leanExcerpt": code,
                }],
                "unresolved": [],
            }
        body = json.dumps({"choices": [{"message": {"content": json.dumps(draft, ensure_ascii=False)}}]},
                          ensure_ascii=False).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *_args):
        return


def free_port():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


provider = ThreadingHTTPServer(("127.0.0.1", 0), ProviderHandler)
threading.Thread(target=provider.serve_forever, daemon=True).start()
app_port = free_port()
app_env = os.environ.copy()
app_env.update({
    "LEANDUET_AI_URL": f"http://127.0.0.1:{provider.server_port}/v1/chat/completions",
    "LEANDUET_AI_MODEL": "browser-fixture",
    "LEANDUET_AI_KEY": "",
})
with tempfile.TemporaryFile(mode="w+t") as server_log:
    process = subprocess.Popen([sys.executable, str(ROOT / "server.py"), "--port", str(app_port)],
                               cwd=ROOT, env=app_env, stdout=server_log, stderr=server_log)
    try:
        url = f"http://127.0.0.1:{app_port}/"
        for _ in range(100):
            if process.poll() is not None:
                server_log.seek(0)
                raise RuntimeError("LeanDuet server exited: " + server_log.read())
            try:
                with urllib.request.urlopen(url, timeout=1) as response:
                    if response.status == 200:
                        break
            except OSError:
                time.sleep(0.1)
        else:
            raise RuntimeError("LeanDuet server did not start.")
        with sync_playwright() as playwright:
            browser = playwright.chromium.launch(executable_path=os.environ.get("LEANDUET_CHROMIUM_PATH"))
            page = browser.new_page(viewport={"width": 1440, "height": 900})
            errors = []
            console_errors = []
            failed_requests = []
            page.on("pageerror", lambda error: errors.append({"message": str(error), "stack": error.stack}))
            page.on("console", lambda message: console_errors.append({"text": message.text, "location": message.location}) if message.type == "error" else None)
            page.on("requestfailed", lambda request: failed_requests.append({"url": request.url, "failure": request.failure}))
            page.on("dialog", lambda dialog: dialog.accept())
            native_page = browser.new_page(viewport={"width": 1440, "height": 900})
            native_page.on("dialog", lambda dialog: dialog.accept())
            native_page.goto(url)
            native_page.locator("#newDoc").click()
            draft = (
                "**定理** nativeBrowser\n给定 P：$Prop$。\n给定 Q：$Prop$。\n"
                "假设 hp：$P$。\n假设 hq：$Q$。\n证明目标：$P \\land Q$。\n\n"
                "**证明**\n由 $P$ 且 $Q$，得 $P \\land Q$。"
            )
            field = native_page.locator("#mathDocument")
            field.fill(draft)
            # The integrated editor obtains an environment revision before
            # solving; the legacy draft-discourse endpoint is not used here.
            with native_page.expect_response("**/api/native-environment", timeout=90000) as environment_request:
                with native_page.expect_response("**/api/draft-incremental", timeout=90000) as request:
                    native_page.locator("#compileMathDocument").click()
            assert environment_request.value.ok, environment_request.value.text()
            assert request.value.ok, request.value.text()
            environment = environment_request.value.json()
            checked = request.value.json()
            assert isinstance(environment["epoch"], str), environment
            assert checked["environment"]["reusable"] == environment["reusable"], checked
            if environment["reusable"]:
                assert checked["environment"]["epoch"] == environment["epoch"], checked
            assert checked["result"]["format"] == "leanduet.draft-discourse", checked
            expect(native_page.locator("#mathFormalizationStatus")).to_contain_text("原生语义求解")
            choices = native_page.locator(".mathProofChoice")
            expect(choices.first).to_be_visible()
            choices.first.click()
            occurrences = native_page.locator(".nativeDraftOccurrences")
            expect(occurrences).to_contain_text("Shared proof occurrences")
            occurrences.locator("summary").click()
            expect(occurrences).to_contain_text("proof/arg")
            expect(occurrences).to_contain_text("hp #")
            expect(occurrences).to_contain_text("hq #")
            native_page.locator("#applyMathFormalization").click()
            native_page.locator("#check").click()
            expect(native_page.locator("#verifyState")).to_have_text("Lean passed", timeout=90000)
            expect(native_page.locator("#output")).to_contain_text("Transitive axioms: none")
            expect(field).to_have_value(draft)
            prior = native_page.locator("#lean").input_value()
            field.fill(draft.replace("假设 hq：$Q$。\n", ""))
            native_page.locator("#compileMathDocument").click()
            expect(native_page.locator("#mathFormalizationDiagnostics")).to_contain_text("原生求解未获得完整证明", timeout=90000)
            expect(native_page.locator("#applyMathFormalization")).to_be_hidden()
            expect(native_page.locator("#lean")).to_have_value(prior)
            assert ProviderHandler.request_count == 0
            open_draft = (
                "**定理** nativeOpenBrowser\n给定 P：$Prop$。\n给定 Q：$Prop$。\n"
                "假设 hp：$P$。\n假设 hq：$Q$。\n假设 hq2：$Q$。\n"
                "证明目标：$P \\land Q$。\n\n**证明**\n应用 And.intro | | hp ?"
            )
            field.fill(open_draft)
            native_page.locator("#compileMathDocument").click()
            open_rows = native_page.locator(".nativeOpenObligation")
            expect(open_rows).to_have_count(2, timeout=90000)
            expect(native_page.locator("#applyMathFormalization")).to_be_hidden()
            expect(native_page.locator(".nativeObligationChoice")).to_have_count(2)
            native_page.locator(".nativeObligationChoice").filter(has_text="hq2 #").click()
            expect(native_page.locator("#applyMathFormalization")).to_be_visible(timeout=90000)
            expect(open_rows).to_have_count(0)
            native_page.locator("#applyMathFormalization").click()
            assert "hq2" in native_page.locator("#lean").input_value()
            native_page.locator("#check").click()
            expect(native_page.locator("#verifyState")).to_have_text("Lean passed", timeout=90000)
            expect(native_page.locator("#output")).to_contain_text("Transitive axioms: none")
            expect(field).to_have_value(open_draft)
            assert ProviderHandler.request_count == 0
            multi = (
                "**定理** nativeBrowserFirst\n给定 P：$Prop$。\n假设 hp：$P$。\n"
                "证明目标：$P \\land P$。\n\n**证明**\n应用 And.intro | | hp hp\n\n"
                "**定理** nativeBrowserSecond\n给定 P：$Prop$。\n假设 hp：$P$。\n"
                "证明目标：$P \\land P$。\n\n**证明**\n应用 nativeBrowserFirst | P | hp\n"
            )
            field.fill(multi)
            with native_page.expect_response("**/api/draft-document-incremental", timeout=180000) as response:
                native_page.locator("#compileMathDocument").click()
            assert response.value.ok, response.value.text()
            rows = native_page.locator(".nativeDocumentDeclaration")
            expect(rows).to_have_count(2, timeout=90000)
            expect(rows.nth(1)).to_contain_text("Direct document dependencies: nativeBrowserFirst")
            native_page.locator("#applyMathFormalization").click()
            assert "nativeBrowserSecond" in native_page.locator("#lean").input_value()
            native_page.locator("#check").click()
            expect(native_page.locator("#verifyState")).to_have_text("Lean passed", timeout=90000)
            expect(native_page.locator("#output")).to_contain_text("Transitive axioms: none")
            prior = native_page.locator("#lean").input_value()
            field.fill(multi.replace("应用 And.intro | | hp hp", "应用 And.intro | | hp ?", 1))
            native_page.locator("#compileMathDocument").click()
            expect(rows.nth(1)).to_contain_text("not-elaborated", timeout=90000)
            expect(native_page.locator("#applyMathFormalization")).to_be_hidden()
            assert native_page.locator("#lean").input_value() == prior
            assert ProviderHandler.request_count == 0
            mixed = (
                "**定义** nativeBrowserZero\n定义类型：$Nat$。\n定义值：$0$。\n\n"
                "**定理** nativeBrowserZeroProof\n假设 h：$0 = 0$。\n"
                "证明目标：$nativeBrowserZero = 0 \\land nativeBrowserZero = 0$。\n\n"
                "**证明**\n由 $nativeBrowserZero = 0$ 且 $nativeBrowserZero = 0$，得 "
                "$nativeBrowserZero = 0 \\land nativeBrowserZero = 0$。\n"
            )
            field.fill(mixed)
            with native_page.expect_response("**/api/draft-document-incremental", timeout=180000) as response:
                native_page.locator("#compileMathDocument").click()
            assert response.value.ok, response.value.text()
            expect(rows).to_have_count(2, timeout=90000)
            expect(rows.nth(0)).to_contain_text("kernel-admitted")
            expect(rows.nth(1)).to_contain_text("Direct document dependencies: nativeBrowserZero")
            native_page.locator("#applyMathFormalization").click()
            native_page.locator("#check").click()
            expect(native_page.locator("#verifyState")).to_have_text("Lean passed", timeout=90000)
            prior = native_page.locator("#lean").input_value()
            field.fill(mixed.replace("定义值：$0$。","定义值：$1$。"))
            native_page.locator("#compileMathDocument").click()
            expect(rows.nth(1)).to_contain_text("blocked", timeout=90000)
            expect(native_page.locator("#applyMathFormalization")).to_be_hidden()
            assert native_page.locator("#lean").input_value() == prior
            assert ProviderHandler.request_count == 0
            native_page.close()

            definition_page = browser.new_page(viewport={"width": 1440, "height": 900})
            definition_page.on("dialog", lambda dialog: dialog.accept("roundtripBrowserDef") if dialog.type == "prompt" else dialog.accept())
            definition_page.goto(url)
            definition_page.locator("#newDoc").click()
            original_definition = "def roundtripBrowserDef (x : Nat) : Nat := x\n"
            definition_page.locator("#lean").fill(original_definition)
            with definition_page.expect_response("**/api/read-definitions", timeout=180000) as response:
                definition_page.locator("#readNativeDefinitions").click()
            assert response.value.ok, response.value.text()
            expect(definition_page.locator(".nativeDocumentDeclaration")).to_have_count(1, timeout=180000)
            assert "**定义** roundtripBrowserDef" in definition_page.locator("#mathDocument").input_value()
            assert definition_page.locator("#lean").input_value() == original_definition
            expect(definition_page.locator("#applyMathFormalization")).to_be_visible()
            assert ProviderHandler.request_count == 0
            definition_page.close()

            page.goto(url)
            assert not errors, (f"Page errors before interaction: {errors}; "
                                f"console_errors={console_errors}; failed_requests={failed_requests}")
            page.locator('[data-view="document"]').click()
            math_view = page.locator("#mathDocumentView")
            view_state = math_view.evaluate("el => ({hidden: el.hidden, display: getComputedStyle(el).display})")
            tab_state = page.locator('[data-view="document"]').get_attribute("aria-pressed")
            if not page.locator("#mathDocument").is_visible():
                raise AssertionError(
                    f"Document tab did not reveal the Markdown editor; view={view_state}, "
                    f"aria-pressed={tab_state}, page_errors={errors}, console_errors={console_errors}, "
                    f"failed_requests={failed_requests}"
                )
            assert not errors, (f"Page errors opening document view: {errors}; "
                                f"console_errors={console_errors}; failed_requests={failed_requests}")
            expect(page.locator("#mathDocument")).to_be_visible()
            page.locator("#newDoc").click()
            page.locator("#mathDocument").fill(DOCUMENT)
            formalize = page.locator("#formalizeMathDocument")
            expect(formalize).to_be_visible()
            formalize.click()
            expect(page.locator("#mathFormalizationStatus")).to_contain_text("Lean 尚未运行", timeout=30000)
            original_lean = page.locator("#lean").input_value()
            expect(page.locator("#lean")).to_have_value(original_lean)
            expect(page.locator("#mathFormalizationSteps")).to_contain_text("source fidelity not checked")
            page.locator("#applyMathFormalization").click()
            expect(page.locator("#verifyState")).to_contain_text("Not checked · AI candidate")
            expect(page.locator("#lean")).to_have_value(LEAN_OK)
            page.locator("#check").click()
            expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=30000)
            expect(page.locator("#output")).to_contain_text("Transitive axioms")
            expect(page.locator("#output")).to_contain_text("Transitive axioms: none")
            expect(page.locator("#output")).not_to_contain_text("LEANDUET_FORMALIZATION_AXIOM_AUDIT")
            page.locator(".mathFormalizationStep button").first.click()
            selected_source = page.locator("#mathDocument").evaluate("el => el.value.slice(el.selectionStart, el.selectionEnd)")
            assert "证明" in selected_source or "定理" in selected_source, selected_source
            page.locator(".mathFormalizationStep button").last.click()
            selected_lean = page.locator("#lean").evaluate("el => el.value.slice(el.selectionStart, el.selectionEnd)")
            assert "theorem identity_implication" in selected_lean, selected_lean

            # A hand edit must not be forced through the restricted controlled
            # parser, even with automatic synchronization enabled. Its old
            # source-to-code offsets are no longer valid.
            edited = LEAN_OK.replace("identity_implication", "edited_identity")
            page.locator("#lean").fill(edited)
            expect(page.locator("#mathFormalizationStatus")).to_contain_text("右侧 Lean 已人工修改")
            expect(page.locator("#mathFormalizationSteps").get_by_role("button", name="Lean 候选代码 · 跳转")).to_have_count(0)
            with page.expect_response("**/api/check", timeout=120000) as edited_check:
                page.locator("#check").click()
            checked = edited_check.value.json()
            assert checked["status"] == "passed", checked
            assert set(checked["axiomsByDeclaration"]) == {"edited_identity"}, checked
            expect(page.locator("#verifyState")).to_have_text("Lean passed")
            expect(page.locator("#lean")).to_have_value(edited)

            previous_lean = page.locator("#lean").input_value()
            page.locator("#mathDocument").fill(DOCUMENT + "\n\nfail-check")
            formalize.click()
            expect(page.locator("#mathFormalizationStatus")).to_contain_text("Lean 尚未运行", timeout=30000)
            expect(page.locator("#lean")).to_have_value(previous_lean)
            expect(page.locator("#mathFormalizationCandidate")).to_contain_text("unknownName")
            assert "fail-check" in page.locator("#mathDocument").input_value()
            page.locator("#applyMathFormalization").click()
            expect(page.locator("#lean")).to_have_value(LEAN_BAD)
            page.locator("#check").click()
            expect(page.locator("#verifyState")).to_contain_text("failed", timeout=30000)
            expect(page.locator("#output")).to_contain_text("unknownName")
            expect(page.locator("#lean")).to_have_value(LEAN_BAD)

            page.locator("#mathDocument").fill(TYCHONOFF_DOCUMENT)
            lean_before_unresolved = page.locator("#lean").input_value()
            with page.expect_response(lambda response: response.url.endswith("/api/math-formalize") and
                                      response.request.method == "POST") as response_info:
                formalize.click()
            unresolved_result = response_info.value.json()
            assert unresolved_result["allSourceSpansAccounted"] is True
            assert unresolved_result["completeSourceCoverage"] is False
            assert unresolved_result["steps"] == [] and unresolved_result["declarations"] == []
            assert unresolved_result["candidateSource"] == "" and unresolved_result["readyToLoad"] is False
            assert unresolved_result["unresolved"]
            expect(page.locator("#mathFormalizationStatus")).to_contain_text("无法可靠转换", timeout=30000)
            expect(page.locator("#mathFormalizationCandidate")).to_contain_text("没有生成可加载的 Lean 代码")
            expect(page.locator("#mathFormalizationUnresolved .mathFormalizationStep").first).to_be_visible()
            assert page.locator("#mathFormalizationUnresolved .mathFormalizationStep").count() > 0
            expect(page.locator("#applyMathFormalization")).to_be_hidden()
            expect(page.locator("#mathDocument")).to_have_value(TYCHONOFF_DOCUMENT)
            expect(page.locator("#lean")).to_have_value(lean_before_unresolved)
            assert not errors, (f"page_errors={errors}; console_errors={console_errors}; "
                                f"failed_requests={failed_requests}")
            browser.close()
    finally:
        process.terminate()
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=5)
        provider.shutdown()
        provider.server_close()
