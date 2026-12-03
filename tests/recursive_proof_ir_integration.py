"""Native recursive proof projection, exact reconstruction and scope checks."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from semantic import inspect_recursive_proof, inspect_ir

SCRIPT = """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {reconstructProofIR} from './web/recursive-proof-ir.mjs';
const {ir,original,scenario}=JSON.parse(fs.readFileSync(0,'utf8'));
const result=reconstructProofIR(ir);
assert.deepEqual(result.term,original.judgment.term);
assert.equal(result.status,'exact-native-structure');
const apps=result.steps.filter(s=>s.kind==='application');
if(scenario==='nested'){
 assert.ok(apps.length>=3, result);
 assert.ok(apps.some(s=>s.children.some(p=>apps.some(a=>a.path===p))));
}
const bad=structuredClone(ir);
function nodes(n){return [n,...n.edges.flatMap(e=>nodes(e.node))];}
const binder=nodes(bad.root).find(n=>n.kind==='lambda');
assert.ok(binder);
binder.binderSlot+=1000;
assert.throws(()=>reconstructProofIR(bad),/Binder identity/);
const badArg=structuredClone(ir);
const app=nodes(badArg.root).find(n=>n.kind==='application'&&n.edges.some(e=>e.role==='argument'));
if(app){
 const edge=app.edges.find(e=>e.role==='argument');
 edge.index=999;
 assert.throws(()=>reconstructProofIR(badArg),/proof argument/);
}
console.log(JSON.stringify({scenario,nodes:result.nodes,opaque:result.opaque}));
"""

def run(source, scenario):
    ir = inspect_recursive_proof(source, "root")
    original = inspect_ir(source, "root")
    assert ir["root"]["judgment"]["roundTrip"]["freshContextChecked"]
    subprocess.run(["node", "--input-type=module", "-e", SCRIPT],
                   input=json.dumps(dict(ir=ir, original=original, scenario=scenario)),
                   text=True, encoding="utf-8", cwd=ROOT, check=True)

run("theorem nested (P Q : Prop) (h : P ∧ Q) : Q ∧ P := And.intro (And.right h) (And.left h)\n", "nested")
run("theorem scoped (P : Prop) (h : P) : P → P := fun h => h\n", "shadowing")
run("theorem localDef (P : Prop) (h : P) : P := let hh : P := h; hh\n", "local-definition")
print("Native proof children, local binders and retained complements reconstruct the original term.")
