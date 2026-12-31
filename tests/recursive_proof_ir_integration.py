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
run("theorem scopedDemo (P : Prop) (h : P) : P → P := fun h => h\n", "shadowing")
run("theorem localDef (P : Prop) (h : P) : P := let hh : P := h; hh\n", "local-definition")
print("Native proof children, local binders and retained complements reconstruct the original term.")

# Exercise the existing declaration application engine with actual nested
# proof terms, rather than artificially replacing each subproof with a name.
from semantic import declaration_signatures, apply_declaration_plans, extract

def walk(n):
    yield n
    for c in n["children"]:
        yield from walk(c)

source = "theorem nested_replay (P Q : Prop) (h : P ∧ Q) : Q ∧ P := And.intro (And.right h) (And.left h)\n"
path = next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference") == "And.intro")
tree = inspect_recursive_proof(source, path)
original = inspect_ir(source, path)
entry = declaration_signatures(["And.intro"], source=source)["entries"][0]
script = """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {proofSubtree} from './web/recursive-proof-ir.mjs';
import {planDeclarationApplication} from './web/declaration-application.mjs';
const {tree,original,entry}=JSON.parse(fs.readFileSync(0,'utf8'));
const args=tree.root.edges.filter(e=>e.role==='argument');
assert.equal(args.length,2);
const slots=entry.binders.filter(b=>b.role==='proof');
const sub=args.map(e=>proofSubtree(tree,e.node.path));
const plan=xs=>planDeclarationApplication(entry,original,slots.map((b,i)=>({index:b.index,proof:xs[i]})));
const plans=[plan(sub),plan([...sub].reverse())];
assert.equal(plans[0].arguments.filter(a=>a.kind==='proof').length,2);
console.log(JSON.stringify(plans));
"""
plans = json.loads(subprocess.run(["node", "--input-type=module", "-e", script],
    input=json.dumps(dict(tree=tree, original=original, entry=entry)),
    text=True, encoding="utf-8", cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout)
results = apply_declaration_plans(source, path, plans)["results"]
assert results[0]["status"] == "locally-checked", results
assert results[0]["ir"]["judgment"]["term"] == original["judgment"]["term"], results
assert results[1]["status"] == "not-validated", results
print("Existing declaration application accepts recursive proof arguments and rejects swapped incompatible types.")


# The left proof is extracted under h : P x. The target lies under
# k : P y with a different slot and an extra assumption. Both predicate
# and object dependencies must be mapped, not just the visible proof name.
source = """theorem contextTransport (A : Type) (P : A → Prop) (x y : A) :
    (P x → P x) ∧ (True → P y → P y ∧ P y) :=
  And.intro (fun h => h) (fun _ k => And.intro k k)
"""
reading = list(walk(extract(source)["tree"]))
target_path = next(n["path"] for n in reading if n.get("reference") == "And.intro" and n["path"] != next(a["path"] for a in reading if a.get("reference") == "And.intro"))
source_path = next(n["path"] for n in reading if n["kind"] == "hypothesis" and n["term"] == "h")
proof = inspect_recursive_proof(source, source_path)
target = inspect_ir(source, target_path)
entry = declaration_signatures(["And.intro"], source=source)["entries"][0]
script = """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {proofDependencies,transportProof,composeProofRenamings} from './web/proof-context-transport.mjs';
import {planDeclarationApplication} from './web/declaration-application.mjs';
const {proof,target,entry}=JSON.parse(fs.readFileSync(0,'utf8'));
const needed=proofDependencies(proof);
assert.deepEqual(needed.map(d=>d.display),['A','P','x','h']);
const targetSlot=name=>target.judgment.context.find(d=>d.display===name).slot;
const map=needed.map(d=>({from:d.slot,to:targetSlot(({x:'y',h:'k'})[d.display]??d.display)}));
const moved=transportProof(proof,target,map);
assert.deepEqual(moved.term,['local',targetSlot('k')]);
assert.notEqual(map.at(-1).from,map.at(-1).to);
const identity=map.map(a=>({from:a.to,to:a.to}));
assert.deepEqual(composeProofRenamings(map,identity),map);
assert.throws(()=>transportProof(proof,target,map.slice(1)),/every dependency/);
assert.throws(()=>transportProof(proof,target,map.map((a,i)=>i===2?{...a,to:targetSlot('x')}:a)),/Dependent declaration/);
const binders=entry.binders.filter(b=>b.role==='proof');
const plan=planDeclarationApplication(entry,target,binders.map(b=>({index:b.index,proof,renaming:map})));
const stale=structuredClone(plan);
stale.arguments.find(a=>a.kind==='proof').context[0].display='stale';
console.log(JSON.stringify([plan,stale]));
"""
plans = json.loads(subprocess.run(["node", "--input-type=module", "-e", script],
    input=json.dumps(dict(proof=proof,target=target,entry=entry)),
    text=True,encoding="utf-8",cwd=ROOT,stdout=subprocess.PIPE,check=True).stdout)
results = apply_declaration_plans(source,target_path,plans)["results"]
assert results[0]["status"] == "locally-checked", results
assert results[0]["ir"]["judgment"]["term"] == target["judgment"]["term"], results
assert results[1]["status"] == "not-validated", results
print("Dependent proof transported across different local scopes; stale context rejected.")


# Transport a genuinely composite proof with a bound object. Free slots
# change while the bound variable under the lambda remains index zero.
source = """theorem transportBinder (A : Type) (P : A → Prop) (x y : A) :
    ((∀ z : A, P z → P x) → ∀ z : A, P z → P x) ∧
    (True → (∀ z : A, P z → P y) → (∀ z : A, P z → P y) ∧ (∀ z : A, P z → P y)) :=
  And.intro (fun h z hz => And.left (And.intro (h z hz) hz)) (fun _ k => And.intro (fun z hz => And.left (And.intro (k z hz) hz)) (fun z hz => And.left (And.intro (k z hz) hz)))
"""
reading = list(walk(extract(source)["tree"]))
outer = next(n["path"] for n in reading if n.get("reference") == "And.intro")
target_path = outer + "/arg3/body/body"
assert any(n["path"] == target_path and n.get("reference") == "And.intro" for n in reading), reading
source_path = outer + "/arg2/body"
proof = inspect_recursive_proof(source,source_path)
target = inspect_ir(source,target_path)
entry = declaration_signatures(["And.intro"],source=source)["entries"][0]
script = """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {proofDependencies,transportProof} from './web/proof-context-transport.mjs';
import {planDeclarationApplication} from './web/declaration-application.mjs';
const {proof,target,entry}=JSON.parse(fs.readFileSync(0,'utf8'));
const needed=proofDependencies(proof);
const map=needed.map(d=>({from:d.slot,to:target.judgment.context.find(x=>x.display===(({x:'y',h:'k'})[d.display]??d.display)).slot}));
const moved=transportProof(proof,target,map);
assert.equal(moved.term[0],'lambda');
function bounds(e){if(!Array.isArray(e))return [];if(e[0]==='bound')return [e[1]];return e.flatMap(bounds);}
assert.ok(bounds(moved.term).length>0);
assert.deepEqual(bounds(moved.term),bounds(proof.root.judgment.term));
const binders=entry.binders.filter(b=>b.role==='proof');
console.log(JSON.stringify(planDeclarationApplication(entry,target,binders.map(b=>({index:b.index,proof,renaming:map})))));
"""
plan = json.loads(subprocess.run(["node","--input-type=module","-e",script],
    input=json.dumps(dict(proof=proof,target=target,entry=entry)),
    text=True,encoding="utf-8",cwd=ROOT,stdout=subprocess.PIPE,check=True).stdout)
result = apply_declaration_plans(source,target_path,[plan])["results"][0]
assert result["status"] == "locally-checked", result
# Native inference may choose different hygienic names in implicit Pi
# arguments. Compare the actual ordered supplied proof arguments exactly.
def app_args(term):
    args = []
    while term[0] == "app":
        args.insert(0, term[2])
        term = term[1]
    return term, args

head, args = app_args(result["ir"]["judgment"]["term"])
expected_head, expected_args = app_args(target["judgment"]["term"])
assert head == expected_head and len(args) == len(expected_args)
for row in plan["arguments"]:
    if row["kind"] == "proof":
        assert args[row["index"]] == row["term"], result
assert result["ir"]["judgment"]["type"] == target["judgment"]["type"], result
print("Transport preserves bound variables inside a composite dependent proof.")


# General substitution, not renaming: x maps to Nat.succ y. Two distinct source variables may
# also map to the same target term.
source = """theorem substitutionDemo (P : Nat → Prop) (x z y : Nat) :
    (P x → P z → P x ∧ P z) ∧ (P (Nat.succ y) → (P (Nat.succ y) ∧ P (Nat.succ y)) ∧ (P (Nat.succ y) ∧ P (Nat.succ y))) :=
  And.intro (fun h hx => And.intro h hx) (fun k => And.intro (And.intro k k) (And.intro k k))
"""
reading = list(walk(extract(source)["tree"]))
outer = next(n["path"] for n in reading if n.get("reference") == "And.intro")
source_path = outer + "/arg2/body/body"
target_path = outer + "/arg3/body"
proof = inspect_recursive_proof(source,source_path)
target = inspect_ir(source,target_path)
entry = declaration_signatures(["And.intro"],source=source)["entries"][0]
script = """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {proofDependencies,planProofSubstitution,composeProofSubstitutions} from './web/proof-context-transport.mjs';
import {planDeclarationApplication} from './web/declaration-application.mjs';
const {proof,target,entry}=JSON.parse(fs.readFileSync(0,'utf8'));
const needed=proofDependencies(proof);
const slot=name=>target.judgment.context.find(d=>d.display===name).slot;
const local=name=>['local',slot(name)];
const succ=['app',['const',[[[],'str','Nat'],'str','succ'],[]],local('y')];
const images={P:local('P'),x:succ,z:succ,h:local('k'),hx:local('k')};
const assignments=needed.map(d=>({from:d.slot,term:images[d.display]}));
const moved=planProofSubstitution(proof,target,assignments);
assert.equal(assignments.filter(a=>JSON.stringify(a.term)===JSON.stringify(succ)).length,2);
const identity=target.judgment.context.map(d=>({from:d.slot,term:['local',d.slot]}));
assert.deepEqual(composeProofSubstitutions(assignments,identity),assignments);
const binders=entry.binders.filter(b=>b.role==='proof');
const make=xs=>planDeclarationApplication(entry,target,binders.map(b=>({index:b.index,proof,substitution:xs})));
const valid=make(assignments);
const wrong=make(assignments.map(a=>a.from===needed.find(d=>d.display==='x').slot?{...a,term:local('y')}:a));
console.log(JSON.stringify([valid,wrong]));
"""
plans = json.loads(subprocess.run(["node","--input-type=module","-e",script],
    input=json.dumps(dict(proof=proof,target=target,entry=entry)),
    text=True,encoding="utf-8",cwd=ROOT,stdout=subprocess.PIPE,check=True).stdout)
results = apply_declaration_plans(source,target_path,plans)["results"]
assert results[0]["status"] == "locally-checked", results
assert results[0]["ir"]["judgment"]["term"] == target["judgment"]["term"], results
assert results[1]["status"] == "not-validated", results
print("General simultaneous substitution accepts compound object terms and noninjective images, rejects invalid dependent types.")

# The early unit suite runs before CI installs Lean. Exercise the real Lake
# benchmark here as well, with the pinned toolchain available.
subprocess.run([sys.executable, "-m", "unittest", "discover", "-s", "tests",
                "-p", "test_project_benchmark.py"], cwd=ROOT, check=True)
