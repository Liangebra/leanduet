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
