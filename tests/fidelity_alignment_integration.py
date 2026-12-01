"""Exercise candidate alignment in actual Lean, including local branch goals."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import fidelity_alignment as alignment

source = """-- 中文说明
theorem helper (P : Prop) (h : P) : P := h

theorem branches (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  · -- 左分支
    exact Or.inr hp
  · -- 右分支
    exact Or.inl hq
"""
def step(text, name):
    start = source.encode().index(text.encode())
    return {"id": name, "sourceNodeIds": ["source:" + name], "leanExcerpt": text,
            "leanRange": {"startByte": start, "endByte": start + len(text.encode())}}

trace = alignment.trace_candidate_declaration(source, "branches")
result = alignment.align_steps(source, [
    step("exact Or.inr hp", "left"), step("exact Or.inl hq", "right"),
    step("-- 中文说明", "unrelated"),
], {"branches": trace})
assert result["steps"][0]["status"] == "contains_tactic_observation", result
assert result["steps"][1]["status"] == "contains_tactic_observation", result
assert result["steps"][2]["status"] == "no_observed_declaration", result
catalog = {row["id"]: row for row in result["observations"]}
def locals_for(step):
    return {local["name"] for ref in step["containedObservationIds"]
            for goal in catalog[ref]["goalsBefore"] for local in goal.get("localContext", [])}
left, right = map(locals_for, result["steps"][:2])
assert "hp" in left and "hq" not in left, (left, right)
assert "hq" in right and "hp" not in right, (left, right)
print("Actual Lean step alignment preserves UTF-8 ranges and separate branch assumptions.")
