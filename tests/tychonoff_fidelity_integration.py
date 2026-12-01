"""Mathlib-based fidelity controls, not an AI translation experiment."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import fidelity

project = Path(sys.argv[1]).resolve()
source = (ROOT / "research/tychonoff/TychonoffAlexander.lean").read_text(encoding="utf-8")
# Independent negative controls: a valid proof of exactly the same theorem
# that skips the source proof, and a valid proof of an unrelated weak claim.
source += """

theorem control_product_shortcut
    {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] :
    CompactSpace (∀ i, X i) := Pi.compactSpace

theorem control_weakened : True := True.intro
"""
reference = "control_product_shortcut"
faithful = "compactSpace_pi_via_alexander"
result = fidelity.audit_source(source, [faithful, reference, "control_weakened"], project)
rows = {row["declaration"]: row for row in result["declarations"]}
required = ["compactSpace_generateFrom", "CompactSpace.nonempty_sInter", "Classical.choose"]
forbidden = ["Pi.compactSpace", "isCompact_univ_pi", "isCompact_pi_infinite"]
baseline = fidelity.route_observations({"declarations": [rows[faithful]]}, required, forbidden)
shortcut = fidelity.route_observations({"declarations": [rows[reference]]}, required, forbidden)
assert all(x["state"] == "observed" for x in baseline["observations"] if x["expected"]), baseline
assert all(x["state"] == "not_observed_in_direct_terms" for x in baseline["observations"] if not x["expected"]), baseline
assert any(x["state"] == "unexpected_reference_observed" for x in shortcut["observations"]), shortcut
same = fidelity.compare_statement(source, faithful, reference, project)
different = fidelity.compare_statement(source, "control_weakened", reference, project)
assert same["status"] == "definitionally_equal", same
assert different["status"] != "definitionally_equal", different
print(json.dumps({"baseline": baseline, "shortcut": shortcut, "sameStatement": same,
                  "weakenedStatement": different}, ensure_ascii=False, indent=2))
