"""Open an unadapted Riemann-hypothesis checkout through the browser UI."""
import functools
from pathlib import Path
import re
import sys
import threading
import http.server

from playwright.sync_api import expect, sync_playwright

ROOT = Path(__file__).resolve().parents[1]
WEB = ROOT / "web"
PROJECT = Path(sys.argv[1]).resolve()
if not (PROJECT / "lean-toolchain").is_file():
    raise SystemExit(f"Not a Lean project directory: {PROJECT}")

handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory=str(WEB))
with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
    threading.Thread(target=server.serve_forever, daemon=True).start()
    url = f"http://127.0.0.1:{server.server_port}/?demo=1"
    with sync_playwright() as p:
        browser = p.chromium.launch()
        page = browser.new_page(viewport={"width": 1440, "height": 900})
        page.set_default_timeout(120_000)
        errors = []
        page.on("pageerror", lambda error: errors.append(str(error)))
        page.goto(url)

        # This is the same directory picker action as a user opening a checkout.
        page.locator("#openProject").click()
        page.locator("#projectDirectory").set_input_files(str(PROJECT))
        expect(page.locator("#projectName")).to_contain_text("riemann-hypothesis", timeout=120_000)
        summary = page.locator("#projectSummary").inner_text()
        counts = re.search(r"(\d+) Lean files, (\d+) declarations", summary)
        assert counts, summary
        file_count, declaration_count = map(int, counts.groups())
        assert file_count >= 800, summary
        assert declaration_count >= 22_000, summary
        expect(page.locator("#projectMetadata")).to_contain_text("leanprover/lean4:v4.37.0-rc1")
        expect(page.locator("#projectMetadata")).to_contain_text("mathlib")
        expect(page.locator("#verifyState")).to_contain_text("Project not checked")
        expect(page.locator("#check")).to_be_hidden()
        expect(page.locator("#projectProgress")).to_contain_text("not compiled")

        # Open the file, then select the declaration to confirm both file-tree
        # navigation and source-range highlighting on the unadapted project.
        page.locator("#projectFilter").fill("OneSidedBound.lean")
        source_file = page.locator("#projectFiles button").filter(has_text="OneSidedBound.lean").first
        expect(source_file).to_be_visible()
        source_path = source_file.get_attribute("title")
        source_file.click()
        expect(page.locator("#codeFilename")).to_have_text(source_path)

        page.locator("#projectFilter").fill("New.grh")
        grh = page.locator(".projectDeclaration").filter(has_text="New.grh").first
        expect(grh).to_be_visible()
        grh.click()
        expect(page.locator("#projectDeclarationDetail")).to_contain_text("New.grh")
        expect(page.locator("#projectDeclarationDetail")).to_contain_text("OneSidedBound.lean")
        expect(page.locator("#codeFilename")).to_have_text(source_path)
        expect(page.locator("#lean")).to_have_attribute("readonly", "")
        assert "theorem grh" in page.locator("#lean").input_value()
        expect(page.locator("#projectDeclarationDetail")).to_contain_text(
            "have not been checked or reconstructed"
        )
        selected = page.locator("#lean").evaluate("el => el.value.slice(el.selectionStart, el.selectionEnd)")
        assert "theorem grh" in selected, selected[:200]

        # The similarly named legacy challenge is explicitly marked incomplete.
        page.locator("#projectFilter").fill("riemannHypothesis")
        challenge = page.locator(".projectDeclaration").filter(has_text="Challenge.lean").first
        expect(challenge).to_be_visible()
        challenge.click()
        expect(page.locator("#codeFilename")).to_have_text("Challenge.lean")
        expect(page.locator("#projectDeclarationDetail")).to_contain_text("sorry/admit")
        assert "sorry" in page.locator("#lean").input_value()

        # The public theorem is a short consequence of New.grh in src/Main.lean.
        main = page.locator(".projectDeclaration").filter(has_text="src/Main.lean").first
        expect(main).to_be_visible()
        main.click()
        expect(page.locator("#codeFilename")).to_have_text("src/Main.lean")
        assert "New.zeta_zeros_on_line New.grh" in page.locator("#lean").input_value()
        assert not errors, errors
        print(f"Real Riemann-hypothesis project opened and navigated in Chromium: {file_count} Lean files, {declaration_count} declarations; no Lean build was run.")
        browser.close()
