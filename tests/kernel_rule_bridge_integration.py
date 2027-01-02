"""Actual native Lean judgments -> multilingual citations -> checked Lean terms."""
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from semantic import extract, inspect_ir, interpret

def walk(n):
    yield n
    for child in n["children"]:
        yield from walk(child)

script = """
import fs from 'node:fs';
import {registerPack} from './web/languages.mjs';
import {renderKernelRuleCitation} from './web/kernel-rule-bridge.mjs';
registerPack(JSON.parse(fs.readFileSync('./examples/language-ur.json','utf8')));
const ir=JSON.parse(fs.readFileSync(0,'utf8'));
const out=['en','zh','ur'].map(lang=>renderKernelRuleCitation(ir,lang));
if(out.some(x=>!x))throw Error('Native inference projection unavailable');
console.log(JSON.stringify(out));
"""
# Same surface expression over a universe-polymorphic carrier: do not
# restrict the native bridge to Nat or erase universe arguments.
source = "theorem native_trans (A : Type u) (a b c : A) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc\n"
path = next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference") == "Eq.trans")
ir = inspect_ir(source, path)
assert ir["universes"], ir
rows = json.loads(subprocess.run(["node", "--input-type=module", "-e", script],
    input=json.dumps(ir, ensure_ascii=False), encoding="utf-8", cwd=root, check=True, capture_output=True).stdout)
assert [row["recovered"]["term"] for row in rows] == ["Eq.trans hab hbc"] * 3, rows
for row in rows:
    assert row["occurrence"]["originalTerm"] == ir["judgment"]["term"], row
    assert row["occurrence"]["premiseSlots"] == row["recovered"]["premiseSlots"], row
terms = [{"term": row["recovered"]["term"], "required": ["hab", "hbc"]} for row in rows]
checked = interpret(source, path, terms)
assert all(r["status"] == "locally-checked" for r in checked["interpretations"]), checked
print("Universe-polymorphic native proof recovered in three languages and locally checked in original Lean context.")


# Real nested proof -> high-level argument -> multilingual citations -> Lean.
# Re-elaborate the resulting theorem and compare the actual proof expression,
# not only the proposition or proof-irrelevant definitional equality.
from semantic import inspect_recursive_proof
argument_script = """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {renderKernelArgument,replayKernelArgument} from './web/kernel-rule-bridge.mjs';
const {ir,rules}=JSON.parse(fs.readFileSync(0,'utf8'));
const out=['zh','en'].map(lang=>renderKernelArgument(ir,lang));
for(const r of out){
 assert.equal(r.status,'native-structural-argument');
 assert.deepEqual(r.steps.map(s=>s.rule),rules);
 assert.equal(r.steps.at(-1).premises[0].path,r.steps[0].path);
}
console.log(JSON.stringify(out.map(r=>replayKernelArgument(ir,r.citations).term)));
"""
for source, head, rules in [
    ("theorem nested_eq (A : Type u) (a b c : A) (hab : a = b) (hac : a = c) : b = c := Eq.trans (Eq.symm hab) hac\n",
     "Eq.trans", ["Eq.symm", "Eq.trans"]),
    ("theorem nested_and (P Q : Prop) (h : P ∧ Q) : Q ∧ P := And.intro (And.right h) (And.left h)\n",
     "And.intro", ["And.right", "And.left", "And.intro"]),
]:
    path = next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference") == head)
    tree = inspect_recursive_proof(source, path)
    native = inspect_ir(source, path)
    terms = json.loads(subprocess.run(["node", "--input-type=module", "-e", argument_script],
        input=json.dumps(dict(ir=tree, rules=rules), ensure_ascii=False),
        cwd=root, encoding="utf-8", check=True, capture_output=True).stdout)
    # Nested terms exceed interpret's flat grammar. Re-elaborate
    # the complete declaration, including its original universe binders.
    assert len(terms) == 2 and terms[0] == terms[1]
    candidate = source.rsplit(" := ", 1)[0] + " := " + terms[0] + "\n"
    other = inspect_ir(candidate, path)
    assert other["universes"] == native["universes"]
    for key in ("context", "term", "type"):
        assert other["judgment"][key] == native["judgment"][key], other
print("Composed Chinese and English citations re-elaborate to the original native proof expression.")

# Check assignments that cannot be recovered by reading parameter spellings.
source = "theorem dependent (P : Prop) (f : {Q : Prop} → Q → Q) (h : P) : P := f h\n"
tree = inspect_recursive_proof(source, "root/body/body/body")
info = tree["root"]["applicationInfo"]
assert info["status"] == "lean-fun-info"
assert info["resultDeps"] == [0]
assert [(r["visibility"], r["role"], r["backDeps"]) for r in info["roles"]] == [
    ("implicit", "type-or-proposition", []), ("explicit", "proof", [0])]
assert info["roles"][1]["domain"] == ["local", 0]
subprocess.run(["node", "--input-type=module", "-e", """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {renderKernelArgument,replayKernelArgument} from './web/kernel-rule-bridge.mjs';
const ir=JSON.parse(fs.readFileSync(0,'utf8'));
const a=renderKernelArgument(ir,'zh');
assert.equal(a.steps[0].signatureEvidence.status,'lean-fun-info');
assert.equal(replayKernelArgument(ir,a.citations).term,'(@f P h)');
ir.root.edges=ir.root.edges.filter(e=>e.role!=='argument');
assert.throws(()=>renderKernelArgument(ir,'zh'),/proof edge/);
"""], input=json.dumps(tree), text=True, cwd=root, check=True)
