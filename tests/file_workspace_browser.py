"""Drive real disk and Lean operations through the file explorer."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile

from playwright.sync_api import expect, sync_playwright

REPO = Path(__file__).resolve().parents[1]
DOCUMENT = (
    "**定理** 设 $P,Q$ 为命题，已知 $P$ 和 $P\\to Q$。则 $Q$ 成立。\n\n"
    "**证明** 由 $P$ 与 $P\\to Q$ 得 $Q$。\n"
)


DOC_DEPENDENCY = (
    "宇宙 u。\n**定理** Notebook.dependency\n给定 T：$Type u$。\n"
    "实例 inst：$Inhabited T$。\n证明目标：$Nonempty T$。\n\n**证明**\n"
    "建立 x：$T$ | default。\n结论：$Nonempty(T)$ | Nonempty.intro using x。\n"
)
DOC_CONSUMER = (
    "依赖 Work.DocA。\n依赖 Lean。\n宇宙 v。\n\n**定理** Notebook.consumer\n"
    "给定 A：$Type v$。\n实例 live：$Inhabited A$。\n证明目标：$Nonempty A$。\n\n"
    "**证明**\n结论：$Nonempty(A)$ | Notebook.dependency using A。\n"
)


DOC_AMBIGUOUS = (
    "**定理** Choice.selected\n给定 P：$Prop$。\n假设 h：$P∧P$。\n"
    "证明目标：$P$。\n\n**证明**\n由 h 得到 $P$。\n"
)


DOC_SEQUENCE = DOC_AMBIGUOUS.replace("Choice.selected", "Section.first") + (
    "\n**定理** Section.second\n给定 Q：$Prop$。\n假设 hq：$Q∧Q$。\n"
    "证明目标：$Q$。\n\n**证明**\n结论：$Q$ | Section.first using Q, hq。\n"
)


def exercise(page, root):
    page.locator("#fileWorkspace summary").click()
    connect = page.locator("#workspaceConnect")
    connect.click()
    files = page.locator("#workspaceFiles")

    def open_file(path):
        files.select_option(path)
        page.locator("#workspaceOpen").click()
        expect(page.locator("#workspaceActive")).to_have_attribute("title", path)

    page.locator("#workspaceIndex").click()
    page.locator("#workspaceQuery").fill("theorem fromDependency")
    page.locator("#workspaceMatches button").first.click()
    expect(page.locator("#workspaceActive")).to_have_text("Work/Nested/B.lean")
    expect(page.locator("#fileWorkspaceStatus")).to_contain_text("Work/A.lean")
    with page.expect_download() as snapshot:
        page.locator("#workspaceSnapshot").click()
    with ZipFile(snapshot.value.path()) as archive:
        assert archive.read("Work/A.lean") == (root / "Work/A.lean").read_bytes()
        assert "leanduet-workspace.json" in archive.namelist()

    open_file("notes/Sequence.md")
    expect(page.locator("#mathDocument")).to_have_value(DOC_SEQUENCE)
    page.locator("#compileMathDocument").click()
    expect(page.locator("#applyMathFormalization")).to_be_hidden()
    page.locator(".mathProofChoice").filter(has_text="And.left h").click()
    page.locator("#applyMathFormalization").click()
    page.locator("#check").click()
    try:
        expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=90_000)
    except AssertionError as exc:
        raise AssertionError("Sequence audit diagnostics: " + page.locator("#output").inner_text()) from exc
    output = page.locator("#output").inner_text()
    assert "Section.first" in output and "Section.second" in output, output
    with page.expect_download() as sequence:
        page.locator("#workspaceConvert").click()
    code = Path(sequence.value.path()).read_text(encoding="utf-8")
    assert "exact And.left h" in code and "exact Section.first Q hq" in code, code

    open_file("notes/Proof.md")
    expect(page.locator("#mathDocument")).to_have_value(DOCUMENT)
    page.locator("#compileMathDocument").click()
    page.locator("#applyMathFormalization").click()
    page.locator("#check").click()
    expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=90_000)
    checked = page.locator("#lean").input_value()
    page.locator("#lean").fill(checked + "\n-- reviewed candidate: no sorry or admit\n")
    page.locator("#check").click()
    expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=90_000)
    with page.expect_download() as exported:
        page.locator("#workspaceConvert").click()
    assert exported.value.suggested_filename == "Proof.lean"
    exported_lean = Path(exported.value.path()).read_text(encoding="utf-8")
    assert "exact duet_h2 duet_h1" in exported_lean and "-- reviewed candidate" in exported_lean

    page.locator("#workspaceCreatePair").click()
    expect(page.locator("#workspaceActive")).to_have_text("notes/Proof.lean")
    assert "exact duet_h2 duet_h1" in (root / "notes/Proof.lean").read_text(encoding="utf-8")
    page.locator("#lean").press("Control+End")
    page.locator("#lean").press("Enter")
    page.locator("#lean").press_sequentially("#print axioms duet_document_theorem")
    page.locator("#workspaceSave").click()
    expect(page.locator("#fileWorkspaceStatus")).to_have_text("Saved notes/Proof.lean")
    page.locator("#workspaceRead").click()
    expect(page.locator("#fileWorkspaceStatus")).to_have_text("Reading · 1/1 declarations", timeout=120_000)
    expect(page.locator("#mathPreview")).to_contain_text("duet_document_theorem")

    page.locator("#workspaceNewPath").fill("notes/New.md")
    page.locator("#workspaceCreate").click()
    expect(page.locator("#workspaceActive")).to_have_text("notes/New.md")
    page.locator("#mathDocument").fill("# Draft with $x^2$\n")
    expect(page.locator("#saveState")).to_have_text("Unsaved file")
    open_file("Work/A.lean")
    original = (root / "Work/A.lean").read_text(encoding="utf-8")
    expect(page.locator("#lean")).to_have_value(original)
    expect(page.locator("#mathDocument")).to_have_value("# Existing counterpart\n")
    expect(page.locator("#mathDocument")).to_have_attribute("readonly", "")
    open_file("notes/New.md")
    expect(page.locator("#mathDocument")).to_have_value("# Draft with $x^2$\n")
    page.locator("#mathDocument").press("Control+s")
    expect(page.locator("#fileWorkspaceStatus")).to_have_text("Saved notes/New.md")
    expect(page.locator("#saveState")).to_have_text("Saved to disk")
    assert (root / "notes/New.md").read_text(encoding="utf-8") == "# Draft with $x^2$\n"

    page.locator("#workspaceNewPath").fill("Work/New.lean")
    page.locator("#workspaceCreate").click()
    expect(page.locator("#workspaceActive")).to_have_text("Work/New.lean")
    page.locator("#lean").fill("def exampleNumber : Nat := 4\n")
    page.locator("#workspaceSave").click()
    expect(page.locator("#fileWorkspaceStatus")).to_have_text("Saved Work/New.lean")
    assert (root / "Work/New.lean").read_text(encoding="utf-8") == "def exampleNumber : Nat := 4\n"

    open_file("notes/Ambiguous.md")
    page.locator("#compileMathDocument").click()
    page.locator(".mathProofChoice").filter(has_text="And.right h").click()
    page.locator("#applyMathFormalization").click()
    page.locator("#check").click()
    expect(page.locator("#verifyState")).to_have_text("Lean passed", timeout=90_000)
    open_file("Work/A.lean")
    open_file("notes/Ambiguous.md")
    expect(page.locator("#verifyState")).to_have_text("Lean passed · previous check")
    expect(page.locator(".mathProofChoice").filter(has_text="And.right h")).to_have_attribute("aria-pressed", "true")

    open_file("Work/A.lean")
    page.locator("#lean").fill(original + "-- editor draft\n")
    (root / "Work/A.lean").write_text(original + "-- external change\n", encoding="utf-8")
    page.locator("#workspaceSave").click()
    expect(page.locator("#fileWorkspaceStatus")).to_contain_text("changed on disk")
    expect(page.locator("#lean")).to_have_value(original + "-- editor draft\n")
    page.locator("#workspaceReload").click()
    expect(page.locator("#lean")).to_have_value(original + "-- external change\n")

    with page.expect_request(lambda req: req.url.endswith("/api/files/proofs"), timeout=120_000) as group, \
         page.expect_download(timeout=120_000) as single:
        page.locator("#workspaceConvert").click()
    assert group.value.post_data_json["declarations"] == ["Proofs.firstProof", "Proofs.unitProof"]
    assert single.value.suggested_filename == "A.md"
    expect(page.locator("#mathPreview")).to_contain_text("firstProof")
    page.locator("#mathPreview").get_by_role("button", name="Lean source · line 2").click()
    proof_line = page.locator("#lean").evaluate(
        "field => field.value.slice(field.selectionStart, field.selectionEnd)"
    )
    assert proof_line.startswith("theorem firstProof"), proof_line

    page.locator("#workspacePair").click()
    expect(page.locator("#workspaceActive")).to_have_text("Work/A.md")
    expect(page.locator("#mathDocument")).to_have_value("# Existing counterpart\n")
    expect(page.locator("#lean")).to_have_value(original + "-- external change\n")
    expect(page.locator("#lean")).to_have_attribute("readonly", "")

    search = page.locator("#workspaceFilter")
    page.locator("#workspaceClearSelection").click()
    search.fill("Work/A.lean")
    page.locator("#workspaceSelectVisible").click()
    search.fill("Nested/B.lean")
    page.locator("#workspaceSelectVisible").click()
    search.fill("")
    expect(page.locator("#workspaceSelectedCount")).to_have_text("2")
    assert files.locator("option:checked").evaluate_all("items => items.map(item => item.value)") == [
        "Work/A.lean", "Work/Nested/B.lean",
    ]

    files.select_option([
        "Work/A.lean", "Work/Nested/B.lean", "Work/Unfinished.lean", "notes/Proof.md", "notes/New.md",
        "Work/DocA.md", "Work/Nested/DocB.md", "notes/Ambiguous.md",
    ])
    with page.expect_download(timeout=180_000) as exported:
        page.locator("#workspaceExport").click()
    with ZipFile(exported.value.path()) as archive:
        assert set(archive.namelist()) == {
            "Sources/Work/A.lean", "Sources/Work/Nested/B.lean", "Sources/Work/Unfinished.lean",
            "Sources/notes/Proof.md", "Sources/notes/New.md", "Sources/Work/DocA.md",
            "Sources/Work/Nested/DocB.md", "Sources/notes/Ambiguous.md",
            "Work/A.md", "Work/Nested/B.md", "Work/Unfinished.md", "notes/Proof.lean", "Conversion report.md",
            "Work/DocA.lean", "Work/Nested/DocB.lean", "notes/Ambiguous.lean",
        }
        reading = archive.read("Work/A.md").decode()
        assert "firstProof" in reading and "unitProof" in reading, reading
        reading = archive.read("Work/Nested/B.md").decode()
        assert "fromDependency" in reading and "firstProof" in reading, reading
        assert "(../A.md)" in reading, reading
        assert "Direct proof constants" in reading or "证明项直接引用" in reading, reading
        report = archive.read("Conversion report.md").decode()
        assert "notes/New.md" in report and "0/1 extracted" in report
        assert "Manually edited Lean" in report
        assert "-- reviewed candidate" in archive.read("notes/Proof.lean").decode()
        assert "sorryAx" in archive.read("Work/Unfinished.md").decode()
        assert "exact And.right h" in archive.read("notes/Ambiguous.lean").decode()
        with tempfile.TemporaryDirectory() as folder:
            exported_project = Path(folder)
            for name in ("lean-toolchain", "lakefile.toml"):
                (exported_project / name).write_bytes((root / name).read_bytes())
            for name in ("Work/DocA.lean", "Work/Nested/DocB.lean"):
                target = exported_project / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(archive.read(name))
            build = subprocess.run(["lake", "build", "+Work.Nested.DocB"], cwd=exported_project,
                                   capture_output=True, text=True, timeout=120)
            assert build.returncode == 0, build.stdout + build.stderr
    print("Workspace file operations, paired reads, and Lean/Markdown multi-file exports passed.")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root / "Work/Nested").mkdir(parents=True)
    (root / "notes").mkdir()
    (root / "lean-toolchain").write_bytes((REPO / "lean-toolchain").read_bytes())
    (root / "lakefile.toml").write_text('name = "workspace"\n[[lean_lib]]\nname = "Work"\n', encoding="utf-8")
    (root / "Work/A.lean").write_text(
        "namespace Proofs\n"
        "theorem firstProof (P : Prop) (h : P) : P := h\n"
        "@[simp] theorem unitProof : True := True.intro\nend Proofs\n", encoding="utf-8",
    )
    (root / "Work/Nested/B.lean").write_text(
        "import Work.A\n\ntheorem fromDependency (P : Prop) (h : P) : P := Proofs.firstProof P h\n",
        encoding="utf-8",
    )
    (root / "Work/Unfinished.lean").write_text("theorem unfinished : True := by sorry\n", encoding="utf-8")
    (root / "Work/DocA.md").write_text(DOC_DEPENDENCY, encoding="utf-8")
    (root / "Work/Nested/DocB.md").write_text(DOC_CONSUMER, encoding="utf-8")
    (root / "Work/A.md").write_text("# Existing counterpart\n", encoding="utf-8")
    (root / "notes/Proof.md").write_text(DOCUMENT, encoding="utf-8")
    (root / "notes/Sequence.md").write_text(DOC_SEQUENCE, encoding="utf-8")
    (root / "notes/Ambiguous.md").write_text(DOC_AMBIGUOUS, encoding="utf-8")
    with tempfile.TemporaryFile(mode="w+t") as log:
        server = subprocess.Popen(
            [sys.executable, str(REPO / "server.py"), "--workspace", str(root), "--port", "0"],
            cwd=REPO, stdout=log, stderr=log,
        )
        try:
            for _ in range(150):
                log.seek(0)
                line = log.readline().strip()
                if line.startswith("LeanDuet: "):
                    break
                assert server.poll() is None, line + log.read()
                time.sleep(0.05)
            else:
                raise RuntimeError("Workspace server did not start")
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(executable_path=os.environ.get("LEANDUET_CHROMIUM_PATH"))
                page = browser.new_page(viewport={"width": 1440, "height": 900})
                errors = []
                page.on("dialog", lambda dialog: dialog.accept())
                page.on("pageerror", lambda error: errors.append(str(error)))
                page.goto(line.removeprefix("LeanDuet: "))
                exercise(page, root)
                assert not errors, errors
        except Exception:
            log.seek(0)
            print(log.read(), file=sys.stderr)
            raise
        finally:
            server.terminate()
            server.wait(timeout=10)
