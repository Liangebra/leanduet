"""Check a pinned upstream proof or the Alexander fragment through the editor."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from urllib.request import urlopen
from zipfile import ZipFile

from playwright.sync_api import expect, sync_playwright

ROOT = Path(__file__).resolve().parents[1]
RH_PATH = "src/Lib/General/Algebra/ValuativeIntegrality.lean"
RH_DECL = "RingHom.isIntegralElem_iff_forall_valuationSubring"


def read_riemann(page, project):
    source = (project / RH_PATH).read_text(encoding="utf-8")
    # Upload the project's original tracked files, without .git or Lake's cache.
    with tempfile.TemporaryDirectory() as directory:
        checkout = Path(directory) / "riemann-hypothesis"
        checkout.mkdir()
        archive = subprocess.Popen(["git", "-C", str(project), "archive", "HEAD"],
                                   stdout=subprocess.PIPE)
        with archive.stdout as files:
            subprocess.run(["tar", "-x", "-C", str(checkout)], stdin=files, check=True)
        assert archive.wait() == 0
        page.locator("#openProject").click()
        page.locator("#projectDirectory").set_input_files(str(checkout))
        expect(page.locator("#projectName")).to_have_text("riemann-hypothesis", timeout=120_000)
        page.locator("#projectFilter").fill(RH_DECL)
        page.locator(".projectDeclaration").filter(has_text=RH_DECL).click()
        expect(page.locator("#lean")).to_have_value(source)
        page.get_by_role("button", name="结构化中文阅读", exact=False).click()
        reading = page.locator(".projectTraceReading")
        expect(reading).to_be_visible(timeout=240_000)
        expect(page.locator("#typedStatus")).to_contain_text("Lean elaborated")
        expect(page.locator("#typedNarrative")).to_contain_text("h_image")
        step = reading.locator("details.derivedStep").filter(
            has=page.locator("summary").filter(has_text="exact Subring.integralClosure_le_iff")
        )
        step.locator(":scope > summary").click()
        step.get_by_text("此目标的局部上下文").click()
        expect(step).to_contain_text("V：")
        expect(step).to_contain_text("执行后没有剩余目标")
        step.get_by_role("button", name="定位原 Lean").click()
        selected = page.locator("#lean").evaluate("el => el.value.slice(el.selectionStart, el.selectionEnd)")
        assert selected.strip() == "exact Subring.integralClosure_le_iff", selected
        expect(page.locator("#lean")).to_have_value(source)
        expect(page.locator("#lean")).to_have_attribute("readonly", "")
    print("Pinned RH proof: Chinese reading, scoped InfoTree evidence, and exact original source jump.")


def export_riemann_readings(page):
    page.locator("#fileWorkspace summary").click()
    page.locator("#workspaceConnect").click()
    page.locator("#workspaceFiles").select_option([RH_PATH, "src/Statements.lean"])
    with page.expect_download(timeout=240_000) as exported:
        page.locator("#workspaceExport").click()
    with ZipFile(exported.value.path()) as archive:
        assert set(archive.namelist()) == {
            RH_PATH.removesuffix(".lean") + ".md", "src/Statements.md", "Conversion report.md",
            "Sources/" + RH_PATH, "Sources/src/Statements.lean",
        }
        proof = archive.read(RH_PATH.removesuffix(".lean") + ".md").decode()
        statements = archive.read("src/Statements.md").decode()
        report = archive.read("Conversion report.md").decode()
        assert RH_DECL in proof and "Classical.choice" in proof and "1/1 extracted" in report, report
        assert "No supported public theorems or lemmas" in statements and "0/0 extracted" in report
    print("Pinned RH workspace exported one verified proof reading and the definitions-only file status.")


def formalize_tychonoff(page):
    document = (ROOT / "research/tychonoff/CoverContradiction.md").read_text(encoding="utf-8")
    page.locator('[data-view="document"]').click()
    page.locator("#newDoc").click()
    editor = page.locator("#mathDocument")
    # Exercise an edit that changes the chosen coordinate consistently across
    # the witness introduction, the dependent predicate, and the local citation.
    document = document.replace("取 i，", "取 j，").replace("i,U", "j,U").replace("x(i)", "x(j)")
    document = document.replace("avoid i U hc", "avoid j U hc")
    editor.fill(document)
    page.locator("#compileMathDocument").click()
    page.locator("#applyMathFormalization").click()
    generated = page.locator("#lean").input_value()
    assert "rcases duet_exists_j with ⟨j, hi⟩" in generated, generated
    assert "exact hn hx" in generated, generated
    assert "sorry" not in generated and "admit" not in generated, generated
    page.locator("#check").click()
    expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=120_000)
    expect(page.locator("#output")).to_contain_text("Transitive axioms: none")
    expect(editor).to_have_value(document)
    print("Alexander fragment: edited Chinese + LaTeX, dependent witnesses, Lean passed, no axioms.")


def check_finite_intersection(page):
    document = (ROOT / "research/tychonoff/FiniteIntersection.md").read_text(encoding="utf-8")
    page.locator('[data-view="document"]').click()
    page.locator("#newDoc").click()
    editor = page.locator("#mathDocument")
    document = document.replace("hfinite", "hfin")
    editor.fill(document)
    page.locator("#compileMathDocument").click()
    page.locator("#applyMathFormalization").click()
    generated = page.locator("#lean").input_value()
    assert "noCover i Q hsub hfin covers" in generated, generated
    assert "let y : (X i) := (p i)" in generated, generated
    page.locator("#check").click()
    expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=120_000)
    output = page.locator("#output").inner_text()
    assert "sorryAx" not in output and "Classical.choice" in output, output
    expect(editor).to_have_value(document)
    print("Alexander finite intersection: edited dependent binders and checked classical proof.")


def check_compact_choice(page):
    document = (ROOT / "research/tychonoff/CompactCoordinateChoice.md").read_text(encoding="utf-8")
    page.locator('[data-view="document"]').click()
    page.locator("#newDoc").click()
    editor = page.locator("#mathDocument")
    document = document.replace("finiteHere", "atCoordinate")
    editor.fill(document)
    page.locator("#compileMathDocument").click()
    page.locator("#applyMathFormalization").click()
    generated = page.locator("#lean").input_value()
    assert "CompactSpace.nonempty_sInter closedHere atCoordinate" in generated, generated
    assert "Classical.axiomOfChoice each" in generated, generated
    page.locator("#check").click()
    expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=120_000)
    output = page.locator("#output").inner_text()
    assert "sorryAx" not in output and "Classical.choice" in output, output
    expect(editor).to_have_value(document)
    print("Compactness and choice: Mathlib resolved qualified declarations and dependent instances.")


def check_image_monotonicity(page):
    document = (ROOT / "research/sets/ImageMonotonicity.md").read_text(encoding="utf-8")
    # Change identifiers to ensure the compiler processes the actual editor input.
    document = document.replace("imageWitness", "targetWitness").replace("hsub", "subsetProof")
    page.locator('[data-view="document"]').click()
    page.locator("#newDoc").click()
    editor = page.locator("#mathDocument")
    editor.fill(document)
    page.locator("#compileMathDocument").click()
    page.locator("#applyMathFormalization").click()
    generated = page.locator("#lean").input_value()
    assert "sourceImage.mp hy" in generated and "targetImage.mpr targetWitness" in generated
    assert "Set.mem_image f S y" in generated and "Set.mem_image f T y" in generated
    import re
    assert "subsetProof x hs" in generated and not re.search(r"\bimage_mono\b", generated), generated
    page.locator("#check").click()
    expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=120_000)
    assert "sorryAx" not in page.locator("#output").inner_text()
    expect(editor).to_have_value(document)

    # Recover a reading from the actual newly elaborated code, not the input
    # Markdown or a hand-authored narration. This is not a claim of prose round-trip.
    result = page.request.post(page.url.rstrip("/") + "/api/structure",
                               data={"source": generated, "profile": "reading"}, timeout=120_000)
    assert result.ok, result.text()
    evidence = result.json()
    assert evidence["declaration"] == "image_monotone_by_witness", evidence
    reading = page.evaluate("""async tree => {
      const {narrate} = await import('./typed-narrative.mjs');
      return narrate(tree,'zh',{style:'argument'});
    }""", evidence["tree"])
    assert any(row["kind"] == "assume" for row in reading), reading
    assert any(row["kind"] == "apply" for row in reading), reading
    assert any(row.get("path") for row in reading), reading
    expect(editor).to_have_value(document)
    expect(page.locator("#lean")).to_have_value(generated)
    print("Set image monotonicity: edited Chinese, generated Lean, native check and term-derived Chinese reading.")


def check_alternatives(page):
    document = "\n".join([
        "**定理**", "给定 P：$Prop$。", "假设 h：$P∧P$。", "证明目标：$P$。",
        "**证明**", "由 h 得到 $P$。",
    ])
    page.locator('[data-view="document"]').click()
    page.locator("#newDoc").click()
    page.locator("#mathDocument").fill(document)
    page.locator("#compileMathDocument").click()
    choices = page.locator(".mathProofChoice")
    expect(choices).to_have_count(2)
    expect(page.locator("#applyMathFormalization")).to_be_hidden()
    for citation in ("And.left h", "And.right h"):
        choices.filter(has_text=citation).click()
        page.locator("#applyMathFormalization").click()
        assert "exact " + citation in page.locator("#lean").input_value()
        # Project-backed Lean elaboration and axiom auditing can outlast
        # Playwright\'s default five-second assertion timeout.
        with page.expect_response(lambda response: response.url.endswith("/api/check") and
                                  response.request.method == "POST", timeout=120_000) as check:
            page.locator("#check").click()
        assert check.value.ok, check.value.text()
        expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=120_000)
        expect(page.locator("#output")).to_contain_text("Transitive axioms: none")
    expect(page.locator("#mathDocument")).to_have_value(document)
    print("Ambiguity: both distinct projection proofs were selected and checked in the same telescope.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--scenario", choices=["rh", "rh-archive", "tychonoff", "finite-intersection", "compact-choice", "image-monotonicity", "alternatives", "all"], default="all")
    args = parser.parse_args()
    with tempfile.TemporaryFile(mode="w+t") as log:
        env = os.environ.copy()
        for name in ("LEANDUET_AI_URL", "LEANDUET_AI_MODEL", "LEANDUET_AI_KEY"):
            env.pop(name, None)
        server = subprocess.Popen([sys.executable, "-u", str(ROOT / "server.py"),
                                   "--project", str(args.project.resolve()),
                                   "--workspace", str(args.project.resolve()), "--port", "0"],
                                  cwd=ROOT, env=env, stdout=log, stderr=log)
        try:
            for _ in range(100):
                log.seek(0)
                first = log.readline().strip()
                if first.startswith("LeanDuet: "):
                    url = first.removeprefix("LeanDuet: ")
                    with urlopen(url, timeout=5):
                        break
                if server.poll() is not None:
                    raise RuntimeError(first + log.read())
                time.sleep(0.1)
            else:
                raise RuntimeError("LeanDuet server did not start")
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(executable_path=os.getenv("LEANDUET_CHROMIUM_PATH"))
                for name, run in (
                    ("rh", lambda page: read_riemann(page, args.project)),
                    ("rh-archive", export_riemann_readings),
                    ("tychonoff", formalize_tychonoff),
                    ("finite-intersection", check_finite_intersection),
                    ("compact-choice", check_compact_choice),
                    ("image-monotonicity", check_image_monotonicity),
                    ("alternatives", check_alternatives),
                ):
                    if args.scenario not in (name, "all"):
                        continue
                    page = browser.new_page(viewport={"width": 1440, "height": 900})
                    errors = []
                    page.on("pageerror", lambda error: errors.append(str(error)))
                    page.on("dialog", lambda dialog: dialog.accept())
                    page.goto(url)
                    try:
                        run(page)
                    except Exception:
                        log.seek(0)
                        print(log.read(), file=sys.stderr)
                        print(page.locator("#projectProgress").text_content(), file=sys.stderr)
                        raise
                    assert not errors, errors
                    page.close()
        finally:
            server.terminate()
            server.wait(timeout=10)


if __name__ == "__main__":
    main()
