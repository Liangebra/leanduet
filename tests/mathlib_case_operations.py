"""Exercise a browser-generated disjunction split against Mathlib and infer_chain."""
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
project = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root))
from semantic import infer_chain, extract

def walk(node):
    yield node
    for child in node.get("children", []):
        yield from walk(child)


# Keep a concrete Nat theorem at the boundary: the browser proposes the case
# operation, infer_chain rebuilds it against the Lean goal, and Mathlib checks
# the resulting term independently.
header = """theorem max_bound_from_disjunction
    (a b c : Nat) (h : a ≤ b ∨ a ≤ c)
    (leftMax : b ≤ max b c) (rightMax : c ≤ max b c) : a ≤ max b c"""
source = "import Mathlib.Data.Nat.Basic\n\n" + header + """ := by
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
        "Browser case draft failed:\n" + browser.stderr + browser.stdout)
steps = json.loads(browser.stdout)

goal = "a ≤ max b c"
required_context = {"a", "b", "c", "h", "leftMax", "rightMax"}
tree = extract(source, project)["tree"]
scoped_targets = []
for node in walk(tree):
    if (not node.get("editable") or node.get("kind") in ("hypothesis", "witness") or
            node.get("type") != goal):
        continue
    names = {entry.get("name") for entry in node.get("scope", [])}
    if required_context.issubset(names):
        scoped_targets.append((names, node))
exact_scope = [node for names, node in scoped_targets if names == required_context]
targets = exact_scope or [node for _, node in scoped_targets]
if not targets:
    raise AssertionError("No editable Lean occurrence exposes the requested Nat context")
# The shallowest exact-scope occurrence is the original target, before its
# disjunction branches introduce additional local hypotheses.
target = min(targets, key=lambda node: len(node["path"]))
candidate = infer_chain(source, target["path"], steps, project)
assert candidate["status"] == "inferred", candidate
assert candidate["goal"] == goal, candidate
assert "cases h with" in candidate["term"], candidate
assert "leftMax" in candidate["term"] and "rightMax" in candidate["term"], candidate
binding_names = {binding.get("name") for binding in candidate.get("bindings", [])}
assert "hab" not in binding_names and "hac" not in binding_names, candidate

nested_candidate = "\\n".join("    " + line for line in candidate["term"].splitlines())
generated_term = ("by\\n  intro a b c h leftMax rightMax\\n  exact (\\n" +
                  nested_candidate + "\\n  )")
generated = header + " := " + generated_term + "\\n"
actual_result = """theorem max_bound_from_disjunction_actual
    (a b c : Nat) (h : a ≤ b ∨ a ≤ c) : a ≤ max b c := by
  apply max_bound_from_disjunction a b c h
  exact Nat.le_max_left b c
  exact Nat.le_max_right b c
"""
with TemporaryDirectory() as tmp:
    target = Path(tmp) / "MaxBoundFromDisjunction.lean"
    target.write_text(
        "import Mathlib.Data.Nat.Basic\n\n" + generated + "\n" + actual_result,
        encoding="utf-8")
    subprocess.run(["lake", "env", "lean", str(target)], cwd=project, check=True)

print("Mathlib Nat: browser case split re-inferred and accepted by Lean; the actual max theorem is discharged using Mathlib bounds")

# The same operation bridge distinguishes intuitionistic negation introduction
# and contradiction elimination from an explicitly classical reductio.
def browser_steps(script, label):
    browser = subprocess.run(
        ["node", "--input-type=module"], input=script, text=True,
        cwd=root, check=False, capture_output=True)
    if browser.returncode:
        raise RuntimeError(label + " browser draft failed:\n" + browser.stderr + browser.stdout)
    return json.loads(browser.stdout)

negation_header = """theorem not_and_from_map
    (P Q : Prop) (h : (P ∧ Q) → False) : ¬ (P ∧ Q)"""
negation_source = "import Mathlib.Data.Nat.Basic\n\n" + negation_header + """ := by
  intro hpq
  exact h hpq
"""
negation_script = """
import {compileNaturalDraft} from './web/natural-draft.mjs';
const context = new Map([
  ['P', 'Prop'], ['Q', 'Prop'], ['h', '(P ∧ Q) → False']
]);
const input = ['assume hpq', '$False$ | from h, hpq'].join(String.fromCharCode(10));
const result = compileNaturalDraft(input, [...context.keys()], context, {goal: '¬ (P ∧ Q)'});
const operation = result.steps[0]?.goalOperation;
if (!result.complete || operation?.kind !== 'negation-introduction' ||
    operation.logic !== 'intuitionistic') throw new Error(JSON.stringify(result));
console.log(JSON.stringify(result.steps));
"""
negation_steps = browser_steps(negation_script, "Negation-introduction")
negation_candidate = infer_chain(negation_source, "root", negation_steps, project)
assert negation_candidate["status"] == "inferred", negation_candidate
assert "Classical.byContradiction" not in negation_candidate["term"], negation_candidate

contradiction_header = """theorem false_from_opposite_facts
    (P : Prop) (hp : P) (hnp : ¬ P) : False"""
contradiction_source = "import Mathlib.Data.Nat.Basic\n\n" + contradiction_header + """ := by
  exact hnp hp
"""
contradiction_script = """
import {compileNaturalDraft} from './web/natural-draft.mjs';
const context = new Map([['P', 'Prop'], ['hp', 'P'], ['hnp', '¬ P']]);
const input = '$False$ | from hnp, hp';
const result = compileNaturalDraft(input, [...context.keys()], context, {goal: 'False'});
if (!result.complete || result.steps.at(-1)?.application !== 'hnp hp') {
  throw new Error(JSON.stringify(result));
}
console.log(JSON.stringify(result.steps));
"""
contradiction_steps = browser_steps(contradiction_script, "Contradiction-elimination")
contradiction_candidate = infer_chain(contradiction_source, "root", contradiction_steps, project)
assert contradiction_candidate["status"] == "inferred", contradiction_candidate

classical_header = """theorem double_negation_classical
    (P : Prop) (hnn : ¬ ¬ P) : P"""
classical_source = "import Mathlib.Data.Nat.Basic\n\n" + classical_header + """ := by
  classical
  exact Classical.byContradiction (fun hn => hnn hn)
"""
classical_script = """
import {compileNaturalDraft} from './web/natural-draft.mjs';
const context = new Map([['P', 'Prop'], ['hnn', '¬ ¬ P']]);
const input = [
  'classical reductio hn',
  '  contradiction',
  '    $False$ | from hnn, hn'
].join(String.fromCharCode(10));
const result = compileNaturalDraft(input, [...context.keys()], context, {goal: 'P'});
const operation = result.steps.at(-1)?.goalOperation;
if (!result.complete || operation?.kind !== 'classical-reductio' ||
    operation.logic !== 'classical') throw new Error(JSON.stringify(result));
console.log(JSON.stringify(result.steps));
"""
classical_steps = browser_steps(classical_script, "Classical-reductio")
classical_candidate = infer_chain(classical_source, "root", classical_steps, project)
assert classical_candidate["status"] == "inferred", classical_candidate
assert "Classical.byContradiction" in classical_candidate["term"], classical_candidate

logic_generated = "\n\n".join([
    negation_header + " := " + negation_candidate["term"],
    contradiction_header + " := " + contradiction_candidate["term"],
    classical_header + " := " + classical_candidate["term"]
]) + "\n"
with TemporaryDirectory() as tmp:
    target = Path(tmp) / "LogicOperations.lean"
    target.write_text("import Mathlib.Data.Nat.Basic\n\n" + logic_generated, encoding="utf-8")
    subprocess.run(["lake", "env", "lean", str(target)], cwd=project, check=True)

print("Mathlib logic: browser candidates compile; intuitionistic negation and classical reductio remain distinct")
