"""Actual Lean evidence: correct theorem vs a shortcut and weaker statement."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import fidelity

source = """theorem existingShortcut (P : Prop) (h : P) : P := h

theorem faithful (P : Prop) (h : P) : P := by
  exact h

theorem shortcut (P : Prop) (h : P) : P := existingShortcut P h

theorem weakened : True := True.intro

universe u v
theorem polyReference {A : Type u} (x : A) : x = x := rfl
theorem polyCandidate {B : Type v} (y : B) : y = y := rfl
"""
result = fidelity.audit_source(source, ["faithful", "shortcut", "weakened"])
rows = {row["declaration"]: row for row in result["declarations"]}
assert "P" in rows["faithful"]["statement"], rows["faithful"]
assert rows["weakened"]["statement"] == "True", rows["weakened"]
assert not rows["shortcut"]["proofEvidence"]["truncated"], rows["shortcut"]
assert "existingShortcut" in {x["name"] for x in rows["shortcut"]["proofEvidence"]["references"]}
assert "existingShortcut" not in {x["name"] for x in rows["faithful"]["proofEvidence"]["references"]}
observations = fidelity.route_observations({"declarations": [rows["shortcut"]]}, forbidden=["existingShortcut"])
assert observations["observations"][0]["state"] == "unexpected_reference_observed", observations
print("Lean fidelity evidence integration passed: actual theorem type and shortcut reference distinguished.")

assert fidelity.compare_statement(source, "faithful", "existingShortcut")["status"] == "definitionally_equal"
assert fidelity.compare_statement(source, "weakened", "existingShortcut")["status"] == "not_definitionally_equal"
assert fidelity.compare_statement(source, "polyCandidate", "polyReference")["status"] == "definitionally_equal"
assert fidelity.compare_statement(source, "weakened", "polyReference")["status"] == "different_universe_arity"
print("Independent statement comparison distinguished weakened propositions and accepted alpha-renamed universes.")
