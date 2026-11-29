"""Exercise a browser-generated disjunction split against Mathlib and infer_chain."""
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
project = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root))
from semantic import infer_chain

# Keep a concrete Nat theorem at the boundary: the browser proposes the case
# operation, infer_chain rebuilds it against the Lean goal, and Mathlib checks
# the resulting term independently.
header = """theorem max_bound_from_disjunction
    (a b c : Nat) (h : a ≤ b ∨ a ≤ c)
    (leftMax : b ≤ max b c) (rightMax : c ≤ max b c) : a ≤ max b c"""
source = header + """ := by
  cases h with
  | inl hab => exact le_trans hab leftMax
  | inr hac => exact le_trans hac rightMax
"""

browser_script = """
import {compileNaturalDraft} from './web/natural-draft.mjs';
const context = new Map([
  ['a', 'Nat'], ['b', 'Nat'], ['c', 'Nat'],
  ['h', '(a ≤ b) ∨ (a ≤ c)'],
  ['leftMax', 'b ≤ max(b,c)'],
  ['rightMax', 'c ≤ max(b,c)']
]);
const goal = 'a ≤ max b c';
const input =
  'cases h, establish bound : $a ≤ max(b,c)$\\n' +
  '  left case hab\\n' +
  '    $a ≤ max(b,c)$ | le_trans using hab, leftMax\\n' +
  '  right case hac\\n' +
  '    $a ≤ max(b,c)$ | le_trans using hac, rightMax\\n' +
  '$a ≤ max(b,c)$ | bound';
const result = compileNaturalDraft(input, [...context.keys()], context, {goal});
if (!result.complete ||
    result.graph.nodes.filter(node => node.kind === 'cases').length !== 1) {
  throw new Error(JSON.stringify(result));
}
console.log(JSON.stringify(result.steps));
"""
browser = subprocess.run(
    ["node", "--input-type=module"], input=browser_script, text=True,
    cwd=root, check=False, capture_output=True)
if browser.returncode:
    raise RuntimeError(
        "Browser case draft failed:\\n" + browser.stderr + browser.stdout)
steps = json.loads(browser.stdout)

candidate = infer_chain(source, "root", steps, project)
assert candidate["status"] == "inferred", candidate
assert "cases h with" in candidate["term"], candidate
assert "leftMax" in candidate["term"] and "rightMax" in candidate["term"], candidate
binding_names = {binding.get("name") for binding in candidate.get("bindings", [])}
assert "hab" not in binding_names and "hac" not in binding_names, candidate

generated = header + " := " + candidate["term"] + "\n"
actual_result = """theorem max_bound_from_disjunction_actual
    (a b c : Nat) (h : a ≤ b ∨ a ≤ c) : a ≤ max b c := by
  apply max_bound_from_disjunction a b c h
  exact Nat.le_max_left b c
  exact Nat.le_max_right b c
"""
with TemporaryDirectory() as tmp:
    target = Path(tmp) / "MaxBoundFromDisjunction.lean"
    target.write_text(
        "import Mathlib.Data.Nat.Max\n\n" + generated + "\n" + actual_result,
        encoding="utf-8")
    subprocess.run(["lake", "env", "lean", str(target)], cwd=project, check=True)

print("Mathlib Nat: browser case split re-inferred and accepted by Lean; the actual max theorem is discharged using Mathlib bounds")