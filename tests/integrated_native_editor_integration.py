"""Acceptance cases for the integrated native editor, not a mock solver."""
from pathlib import Path
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import lean_lsp
import native_environment
import semantic


def make_plan(name, bindings, goal, imports=None):
    return dict(name=name, bindings=bindings, imports=imports or [], goal=goal,
                mode="passage", request={"steps": [
                    {"rule": "And.intro", "premises": [
                        {"kind": "formula", "text": goal.split(" ∧ ")[0]},
                        {"kind": "formula", "text": goal.split(" ∧ ")[1]}],
                     "conclusion": goal}]})


p = dict(name="P", kind="given", type="Prop")
h = dict(name="hp", kind="assume", type="P")
q = dict(name="hq", kind="assume", type="P")
first = make_plan("integratedNative", [p, h], "P ∧ P")
second = make_plan("integratedNative", [p, h, q], "P ∧ P")
metadata = []


def runner(text):
    result, execution = lean_lsp.native_draft(text, None, "integration-pinned-toolchain")
    metadata.append(execution)
    return result


try:
    for plan in (first, second):
        warm = semantic.draft_discourse(plan, runner=runner)
        cold = semantic.draft_discourse(plan)
        assert warm == cold, (warm, cold)
    assert [r["provider"] for r in metadata] == ["Lean LSP", "Lean LSP"], metadata
    assert [r["documentVersion"] for r in metadata] == [1, 2], metadata
    assert not metadata[0]["processReused"] and metadata[1]["processReused"], metadata
finally:
    lean_lsp.close_native_draft()
print("Two edited mathematical queries use one native Lean worker and equal cold elaboration.")


# No simulated cross-file cache: Lake must recompile the actual imported
# dependency closure, then Lean must change its native proof search result.
with tempfile.TemporaryDirectory(prefix="leanduet-cross-file-") as tmp:
    project = Path(tmp) / "project"
    shutil.copytree(ROOT / "tests" / "fixtures" / "project-reader", project,
                    ignore=shutil.ignore_patterns(".lake", ".git"))
    support = project / "src" / "Sample" / "Support.lean"
    core = project / "src" / "Sample" / "Core.lean"
    original = support.read_text(encoding="utf-8")
    support.write_text(original + "\ndef Sample.parameter : Nat := 0\n", encoding="utf-8")
    core.write_text(core.read_text(encoding="utf-8") + "\ndef Sample.forwarded : Nat := Sample.parameter\n",
                    encoding="utf-8")
    imports = ["Sample.Core"]
    evidence = dict(name="h", kind="assume", type="0 = 0")
    goal = "Sample.forwarded = 0 ∧ Sample.forwarded = 0"
    plan = make_plan("integratedCrossFile", [evidence], goal, imports)
    native_environment.prepare_project_imports(project, imports)
    revision0 = native_environment.environment_revision(project)
    checked = semantic.draft_discourse(plan, project)
    assert checked["complete"], checked
    assert len(checked["branch"]["steps"][0]["premiseDomains"][0]) == 1
    support.write_text(original + "\ndef Sample.parameter : Nat := 1\n", encoding="utf-8")
    native_environment.prepare_project_imports(project, imports)
    revision1 = native_environment.environment_revision(project)
    assert revision0["epoch"] != revision1["epoch"], (revision0, revision1)
    blocked = semantic.draft_discourse(plan, project)
    assert not blocked["complete"], blocked
    assert blocked["branch"]["steps"][0]["premiseDomains"][0] == []
    edited = make_plan("integratedCrossFile", [evidence,
        dict(name="h2", kind="assume", type="Sample.forwarded = 0")], goal, imports)
    recovered = semantic.draft_discourse(edited, project)
    assert recovered["complete"], recovered
print("A transitive imported definition edit changes the actual Lean candidate domain; new evidence restores it.")
