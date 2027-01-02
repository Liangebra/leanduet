"""Exercise general declaration application through actual native Lean."""
import json
from pathlib import Path
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from semantic import declaration_signatures, extract, inspect_ir, apply_declaration_plan
project = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None

def walk(node):
    yield node
    for child in node["children"]:
        yield from walk(child)

script = """
import fs from 'node:fs';
import {planDeclarationApplication,recoverDeclarationApplication} from './web/declaration-application.mjs';
const {entry,ir,mode,names}=JSON.parse(fs.readFileSync(0,'utf8'));
const route=recoverDeclarationApplication(entry,ir);
if(!route)throw Error('Native application unavailable');
if(mode==='recover')console.log(JSON.stringify(route));
else{
 const slots=names.map(name=>{
  const matches=ir.judgment.context.filter(d=>d.display===name);
  if(matches.length!==1)throw Error('Local name unavailable');
  return matches[0].slot;
 });
 const proofs=entry.binders.filter(b=>b.role==='proof');
 if(proofs.length!==slots.length)throw Error('Unexpected proof arity');
 const plan=planDeclarationApplication(entry,ir,proofs.map((b,i)=>({index:b.index,slot:slots[i]})));
 console.log(JSON.stringify(plan));
}
"""
def js(entry, ir, mode, names=()):
    return json.loads(subprocess.run(
        ["node", "--input-type=module", "-e", script],
        input=json.dumps(dict(entry=entry,ir=ir,mode=mode,names=names)),
        text=True, encoding="utf-8", cwd=ROOT, capture_output=True, check=True).stdout)

def check(source, rule, names, imports=(), wrong=None, project=None):
    entry = declaration_signatures([rule], list(imports), project)["entries"][0]
    path = next(n["path"] for n in walk(extract(source,project)["tree"]) if n.get("reference")==rule)
    ir = inspect_ir(source,path,project=project)
    plan = js(entry,ir,"plan",names)
    assert plan["status"]=="requires-native-check"
    output = apply_declaration_plan(source,path,plan,project)
    assert output["judgment"]["roundTrip"]["freshContextChecked"], output
    route = js(entry,output,"recover")
    supplied = [a for a in plan["arguments"] if a["kind"]=="local"]
    assert all(route["arguments"][a["index"]]["localSlot"]==a["slot"] for a in supplied), route
    if wrong:
        bad = js(entry,ir,"plan",wrong)
        try:
            apply_declaration_plan(source,path,bad,project)
        except ValueError:
            pass
        else:
            raise AssertionError("Wrong dependent arguments accepted")
    stale = json.loads(json.dumps(plan))
    stale["goal"] = ["sort",["zero"]]
    try:
        apply_declaration_plan(source,path,stale,project)
    except ValueError:
        pass
    else:
        raise AssertionError("Stale goal accepted")
    return plan,route

if project:
    cases=json.loads((ROOT/"tests/fixtures/mathlib-cases.json").read_text(encoding="utf-8"))
    case=next(c for c in cases if c["id"]=="compact-image-continuous")
    source=case["leanImport"]+"\n\n"+case["leanTheoremHeader"]+" := "+case["leanProofBody"]+"\n"
    plan,route=check(source,"IsCompact.image",["hs","hf"],
        ["Mathlib.Topology.Compactness.Compact"],["hf","hs"],project)
    assert any(a["kind"]=="instance" for a in plan["arguments"]),plan
else:
    source="theorem native_trans (A : Type u) (a b c : A) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc\n"
    plan,route=check(source,"Eq.trans",["hab","hbc"],wrong=["hbc","hab"])
    assert any(a["kind"]=="infer" for a in plan["arguments"]),plan
    assert route["universes"],route
    source="theorem native_route (P : Prop) (h1 h2 : P) : P ∧ P := And.intro h1 h2\n"
    _,left=check(source,"And.intro",["h1","h2"])
    _,right=check(source,"And.intro",["h2","h1"])
    assert left["originalTerm"]!=right["originalTerm"],(left,right)
print("Native declaration application checks dependent constraints and preserves selected slots.")


# The same phrase can denote multiple exact declarations. A checked result
# must not erase the selected declaration or equal-typed proof routes.
if not project:
    from semantic import apply_declaration_plans
    source="theorem concept_demo (P Q : Prop) (h : P ∧ Q) : P := And.left h\n"
    path=next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference")=="And.left")
    ir=inspect_ir(source,path)
    inventory=declaration_signatures(["And.right","And.left"],source=source)
    script="""
import fs from 'node:fs';
import {languagePack,registerPack} from './web/languages.mjs';
import {parseRuleIntentCandidates,planConceptCandidates,resolveCheckedConcept} from './web/typed-concept.mjs';
const p=structuredClone(languagePack('en'));p.id='test-concept';p.label='Test';
p.aliases={'And.right':['ambiguous conjunct'],'And.left':['ambiguous conjunct']};registerPack(p);
const {inventory,ir,results}=JSON.parse(fs.readFileSync(0,'utf8'));
const intent=parseRuleIntentCandidates('by ambiguous conjunct using h');
const plan=planConceptCandidates(intent,inventory,ir);
console.log(JSON.stringify(results?resolveCheckedConcept(plan,inventory,results):plan));
"""
    def run_concept(inventory,ir,results=None):
        return json.loads(subprocess.run(["node","--input-type=module","-e",script],
            input=json.dumps(dict(inventory=inventory,ir=ir,results=results)),text=True,
            encoding="utf-8",cwd=ROOT,capture_output=True,check=True).stdout)
    plan=run_concept(inventory,ir)
    assert len(plan["plans"])==2,plan
    result=apply_declaration_plans(source,path,plan["plans"])
    checked=run_concept(inventory,ir,result)
    assert [c["rule"] for c in checked["candidates"]]==["And.left"],checked
    assert checked["unresolved"][0]["rule"]=="And.right",checked
    source="theorem concept_ambiguous (P : Prop) (h : P ∧ P) : P := And.left h\n"
    path=next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference")=="And.left")
    ir=inspect_ir(source,path)
    inventory=declaration_signatures(["And.right","And.left"],source=source)
    plan=run_concept(inventory,ir)
    checked=run_concept(inventory,ir,apply_declaration_plans(source,path,plan["plans"]))
    assert checked["status"]=="ambiguous",checked
    assert [c["rule"] for c in checked["candidates"]]==["And.right","And.left"],checked
    assert checked["candidates"][0]["route"]["originalTerm"]!=checked["candidates"][1]["route"]["originalTerm"]
    print("Lexical ambiguity resolved by native types when possible; distinct valid routes retained.")


# A core declaration absent from the fixed inference table must round-trip.
if not project:
    from semantic import apply_declaration_plans
    source = "theorem unfamiliar_use (P Q : Prop) (hp : P) (hq : Q) : P ∨ Q := Or.inl hp\n"
    path = next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference")=="Or.inl")
    ir = inspect_ir(source,path)
    inventory = declaration_signatures(["Or.inl"],source=source)
    script = """
import fs from 'node:fs';
import {proofDeclarationName,recoverProofCitation,checkProofCitation} from './web/proof-route-realizations.mjs';
const {ir,inventory,results}=JSON.parse(fs.readFileSync(0,'utf8'));
if(proofDeclarationName(ir)!=='Or.inl')throw Error('Wrong native head');
const citation=recoverProofCitation(ir,inventory,'en');
console.log(JSON.stringify(results?checkProofCitation(ir,inventory,citation,results):citation));
"""
    def run_route(results=None):
        return json.loads(subprocess.run(["node","--input-type=module","-e",script],
            input=json.dumps(dict(ir=ir,inventory=inventory,results=results)),
            text=True,encoding="utf-8",cwd=ROOT,capture_output=True,check=True).stdout)
    citation=run_route()
    results=apply_declaration_plans(source,path,citation["plan"]["plans"])
    assert run_route(results)["status"]=="exact-proof-route",results
    print("Declaration outside fixed inference table recovered and replayed.")


# The very same declaration-application engine has two directions.
# Use the first premise's judgment as the starting point for synthesis:
# its goal differs from the conclusion, so expected-type leakage is visible.
from semantic import apply_declaration_plans
if project:
    source = """import Mathlib.Topology.Compactness.Compact
theorem infer_union {X : Type} [TopologicalSpace X] (s t : Set X)
    (hs : IsCompact s) (ht : IsCompact t) : IsCompact (s ∪ t) :=
  IsCompact.union hs ht
"""
    rule, names = "IsCompact.union", ["hs", "ht"]
else:
    source = "theorem infer_trans (A : Type u) (a b c : A) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc\n"
    rule, names = "Eq.trans", ["hab", "hbc"]
tree = extract(source,project)["tree"]
app = next(n for n in walk(tree) if n.get("reference")==rule)
path = app["path"]
original = inspect_ir(source,path,project=project)
inventory = declaration_signatures([rule],project=project,source=source)
entry = inventory["entries"][0]
first = entry["binders"]
first = next(b["index"] for b in first if b["role"]=="proof")
premise_path = path + "/arg" + str(first)
premise = inspect_ir(source,premise_path,project=project)
assert premise["judgment"]["type"] != original["judgment"]["type"]
script = """
import fs from 'node:fs';
import {parseRuleIntentCandidates,planConceptCandidates,resolveCheckedConcept} from './web/typed-concept.mjs';
const {rule,names,ir,inventory,mode,missing,results}=JSON.parse(fs.readFileSync(0,'utf8'));
const query='by '+rule+' using '+names[0]+' and '+(missing?'?':names[1]);
const intent=parseRuleIntentCandidates(query);
const plan=planConceptCandidates(intent,inventory,ir,{mode});
if(plan.plans.length!==1)throw Error(JSON.stringify(plan));
console.log(JSON.stringify(results?resolveCheckedConcept(plan,inventory,results):plan));
"""
def solve(ir,mode,missing=False,results=None):
    return json.loads(subprocess.run(["node","--input-type=module","-e",script],
        input=json.dumps(dict(rule=rule,names=names,ir=ir,inventory=inventory,mode=mode,missing=missing,results=results)),
        text=True,encoding="utf-8",cwd=ROOT,stdout=subprocess.PIPE,check=True).stdout)
plan = solve(premise,"infer")
result = apply_declaration_plans(source,premise_path,plan["plans"],project)
checked = solve(premise,"infer",results=result)
assert checked["status"]=="one-validated-candidate", result
assert checked["candidates"][0]["ir"]["judgment"]["type"]==original["judgment"]["type"]
assert checked["candidates"][0]["ir"]["judgment"]["term"]==original["judgment"]["term"]
plan = solve(original,"check",True)
result = apply_declaration_plans(source,path,plan["plans"],project)
row = result["results"][0]
assert row["status"]=="blocked" and row["ir"] is None, result
assert len(row["obligations"])==1, result
expected = next(d["type"] for d in original["judgment"]["context"] if d["display"]==names[1])
assert row["obligations"][0]["type"]==expected, result
assert solve(original,"check",True,result)["unresolved"][0]["obligations"]==row["obligations"]
print("Native inference reconstructs an application without the conclusion; an explicit proof hole remains a typed obligation:",rule)


# A Goldbach-inspired reuse request supplies a pool of known evidence rather
# than knowing the telescope order in advance. Lean alone checks the mappings.
if not project:
    source = "theorem reuse_trans (A : Type u) (a b c : A) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc\n"
    path = next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference") == "Eq.trans")
    ir = inspect_ir(source, path)
    inventory = declaration_signatures(["Eq.trans"], source=source)
    script = """
import fs from 'node:fs';
import {planDeclarationReuse,resolveDeclarationReuse} from './web/typed-concept.mjs';
const {inventory,ir,pool,budget,results}=JSON.parse(fs.readFileSync(0,'utf8'));
const plan=planDeclarationReuse({rules:['Eq.trans'],required:pool},inventory,ir,{budget});
console.log(JSON.stringify(results?resolveDeclarationReuse(plan,inventory,results):plan));
"""
    def reuse(pool, budget=8, results=None):
        return json.loads(subprocess.run(["node", "--input-type=module", "-e", script],
            input=json.dumps(dict(inventory=inventory, ir=ir, pool=pool, budget=budget, results=results)),
            text=True, encoding="utf-8", cwd=ROOT, capture_output=True, check=True).stdout)
    plan = reuse(["hbc", "hab"])
    assert len(plan["plans"]) <= 8, plan
    checked = reuse(["hbc", "hab"], results=apply_declaration_plans(source, path, plan["plans"]))
    assert any(c["ir"]["judgment"]["term"] == ir["judgment"]["term"] for c in checked["candidates"]), checked
    assert len(checked["candidates"]) == 1, checked
    plan = reuse(["hab"])
    checked = reuse(["hab"], results=apply_declaration_plans(source, path, plan["plans"]))
    expected = next(d["type"] for d in ir["judgment"]["context"] if d["display"] == "hbc")
    assert not checked["candidates"], checked
    assert any(o["type"] == expected for a in checked["attempts"] for o in a["obligations"]), checked
    assert reuse(["hbc", "hab"], 1)["truncated"], "Budget cutoff must remain explicit."
    print("Unordered evidence reuse checked by Lean; missing dependent premise retained.")


# Recursive proof occurrences now consume the same native declaration
# inventory as the existing application planner. Exercise this with the
# actual Mathlib compact-image case in the project-enabled run.
from semantic import inspect_recursive_proof
if project:
    cases = json.loads((ROOT/"tests/fixtures/mathlib-cases.json").read_text(encoding="utf-8"))
    case = next(c for c in cases if c["id"] == "compact-image-continuous")
    source = case["leanImport"]+"\n\n"+case["leanTheoremHeader"]+" := "+case["leanProofBody"]+"\n"
    rule, names = "IsCompact.image", ["hs", "hf"]
else:
    source = "theorem role_demo (A : Type u) (a b c : A) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc\n"
    rule, names = "Eq.trans", ["hab", "hbc"]
path = next(n["path"] for n in walk(extract(source,project)["tree"]) if n.get("reference")==rule)
tree = inspect_recursive_proof(source,path,project)
original = inspect_ir(source,path,project=project)
inventory = declaration_signatures([rule],source=source,project=project)
role_script = """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {recoverArgumentRolesFromEnvironment} from './web/kernel-rule-bridge.mjs';
import {checkProofCitation} from './web/proof-route-realizations.mjs';
const {tree,original,inventory,rule,names,results}=JSON.parse(fs.readFileSync(0,'utf8'));
const before=JSON.stringify(tree),queries=[];
const report=await recoverArgumentRolesFromEnvironment(tree,async requested=>{
 queries.push(requested);
 assert.deepEqual(requested,[rule]);
 return inventory;
});
assert.deepEqual(queries,[[rule]]);
const app=report.applications[0];
assert.equal(app.status,'signature-linked');
assert.equal(app.path,original.path);
assert.deepEqual(app.route.originalTerm,original.judgment.term);
assert.deepEqual(app.arguments.map(a=>a.role),inventory.entries[0].binders.map(b=>b.role));
assert.deepEqual(app.arguments.filter(a=>a.role==='proof').map(a=>a.display),names);
assert.ok(app.proofEvidenceComplete);
assert.equal(app.replayStatus,'requires-native-replay');
assert.ok(app.citation.plan.plans.length===1);
assert.equal(JSON.stringify(tree),before);
const missing=await recoverArgumentRolesFromEnvironment(tree,async()=>({...inventory,entries:[{name:rule,status:'missing'}]}));
assert.equal(missing.applications[0].status,'unresolved');
await assert.rejects(recoverArgumentRolesFromEnvironment(tree,async()=>({...inventory,entries:[]})),/inventory response/);
console.log(JSON.stringify(results?checkProofCitation(original,inventory,app.citation,results):app));
"""
def recover_roles(results=None):
    return json.loads(subprocess.run(["node","--input-type=module","-e",role_script],
        input=json.dumps(dict(tree=tree,original=original,inventory=inventory,rule=rule,names=names,results=results)),
        text=True,encoding="utf-8",cwd=ROOT,check=True,capture_output=True).stdout)

roles = recover_roles()
results = apply_declaration_plans(source,path,roles["citation"]["plan"]["plans"],project)
assert recover_roles(results)["status"] == "exact-proof-route", results
print("Recursive argument roles and native citation replay checked for",rule)
