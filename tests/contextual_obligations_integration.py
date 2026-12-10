"""Exercise shared open obligations and native replay, never proof-by-assumption."""
import copy
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import semantic
import server

JS = """
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {nativeDraftPlan,nativeDraftResult} from './web/document-compiler.mjs';
import {validateOpenObligations,validateOpenApplication,resolveDraftObligation} from './web/contextual-obligations.mjs';
const {source,plan,checked,choice}=JSON.parse(fs.readFileSync(0,'utf8'));
if(!checked){console.log(JSON.stringify(nativeDraftPlan(source)));process.exit(0);}
const o=validateOpenObligations(checked.obligations);
const result=nativeDraftResult(source,plan,checked);
if(choice){
 const hole=o.find(h=>h.origin==='application-premise');
 const slot=hole.context.find(d=>d.display===choice).slot;
 const next=resolveDraftObligation(plan,o,hole.id,slot);
 assert.throws(()=>resolveDraftObligation(plan,o,hole.id,999999));
 const bad=structuredClone(o);bad[0].substitution[0].term=['local',999999];
 assert.throws(()=>validateOpenObligations(bad));
 const graph=structuredClone(checked.branch.openApplication);graph.term=['hole','nonexistent'];
 assert.throws(()=>validateOpenApplication(graph,o));
 const cycle=structuredClone(o);cycle[0].requires=[cycle[0].id];
 assert.throws(()=>validateOpenObligations(cycle));
 console.log(JSON.stringify({next,result}));
}else console.log(JSON.stringify(result));
"""
def js(source,plan=None,checked=None,choice=None):
    return json.loads(subprocess.check_output(["node","--input-type=module","-e",JS],
        input=json.dumps(dict(source=source,plan=plan,checked=checked,choice=choice),ensure_ascii=False),
        cwd=ROOT,text=True,encoding="utf-8"))

source=r"""**定理** nativeOpen
给定 P：$Prop$。
给定 Q：$Prop$。
假设 hp：$P$。
假设 hq：$Q$。
假设 hq2：$Q$。
证明目标：$P \land Q$。

**证明**
应用 And.intro | | hp ?
"""
plan=js(source)
assert plan["mode"]=="application",plan
opened=semantic.draft_discourse(plan)
assert not opened["complete"] and not opened["candidates"] and not opened["projections"],opened
hole=next(o for o in opened["obligations"] if o["origin"]=="application-premise")
root=next(o for o in opened["obligations"] if o["origin"]=="draft-goal")
assert hole["typeStatus"]=="determined" and hole["proofIndex"]==1,hole
assert [d["display"] for d in hole["context"]]==["P","Q","hp","hq","hq2"],hole
assert {d["display"] for d in hole["context"] if d["slot"] in {c["slot"] for c in hole["choices"]}}=={"hq","hq2"},hole
assert root["requires"]==[hole["id"]],root
partial=opened["branch"]["openApplication"]
assert partial["format"]=="leanduet.open-application" and partial["holes"]==[hole["id"]],partial
assert partial["term"][0]=="app" and partial["term"][2]==["hole",hole["id"]],partial
replayed=js(source,plan,opened,"hq2")
assert not replayed["result"]["readyToLoad"] and not replayed["result"]["candidateSource"]
assert replayed["next"]["request"]["proofs"]==["hp","hq2"],replayed
closed=semantic.draft_discourse(replayed["next"])
assert closed["complete"] and not closed["obligations"],closed
result=js(source,replayed["next"],closed)
assert result["readyToLoad"] and "hq2" in result["candidateSource"],result
assert server.check_source_with_axioms(result["candidateSource"],[plan["name"]])["status"]=="passed",result

wrong=copy.deepcopy(plan)
wrong["request"]["proofs"]=["hp","hp"]
try:
    semantic.draft_discourse(wrong)
except ValueError:
    pass
else:
    raise AssertionError("An incompatible proof choice was accepted")
missing=copy.deepcopy(plan)
missing["bindings"]=missing["bindings"][:3]
blocked=semantic.draft_discourse(missing)
assert not blocked["complete"] and not blocked["obligations"][0]["choices"],blocked

# A scoped missing premise records its creation telescope but does not
# escape into the surrounding goal or create an assumption.
scoped=dict(name="nativeOpenWitness",imports=[],bindings=[
    dict(name="P",kind="given",type="Nat → Prop"),
    dict(name="Q",kind="given",type="Nat → Prop"),
    dict(name="h",kind="assume",type="∃ n : Nat, P n")],
    goal="∃ m : Nat, Q m",mode="witness",request={
        "source":"h","witness":"n","propertyName":"hp","property":"P n",
        "steps":[{"premises":[{"kind":"formula","text":"P n"},{"kind":"formula","text":"Q n"}],
                  "conclusion":"P n ∧ Q n","rule":"And.intro"},
                 {"premises":[{"kind":"previous-conclusion"}],"conclusion":"∃ m : Nat, Q m",
                  "rule":"Exists.intro","objects":["n"]}]})
blocked=semantic.draft_discourse(scoped)
assert not blocked["complete"] and not blocked["candidates"],blocked
assert blocked["branch"]["remainingSteps"]==1,blocked
inner=next(o for o in blocked["obligations"] if o["origin"]=="discourse-premise")
outer=next(o for o in blocked["obligations"] if o["origin"]=="draft-goal")
assert [d["display"] for d in inner["context"]]==["P","Q","h","n","hp"],inner
assert [d["display"] for d in outer["context"]]==["P","Q","h"],outer
assert inner["id"] in outer["requires"],outer

# Legacy object-construction route emits the same contextual schema.
lean="theorem objectHole (n i : Nat) (h : i < n) : True := True.intro\n"
o=semantic.object_obligations(lean,"root/body/body/body","Fin.mk","Fin n",["i"],["?"])
assert o["status"]=="blocked" and o["judgment"] is None,o
assert o["obligations"][0]["format"]=="leanduet.contextual-obligation",o
assert o["obligations"][0]["typeStatus"]=="determined" and o["obligations"][0]["choices"],o
print("Contextual obligations share native types, preserve local proof identity and support explicit replay without assumptions.")

# Genuine dependent missing proof types, not merely separate checklist items.
# The second proposition R ?h cannot be encoded as a closed native type
# until the first proof parameter has been selected.
source_dep = """def depPremise (P : Prop) (R : P → Prop) (h : P) (_ : R h) : P := h
theorem depContext (P : Prop) (R : P → Prop) (hp : P) (hr : R hp) : P := hp
"""
path="root/body/body/body/body"
judgment=semantic.inspect_ir(source_dep,path)["judgment"]
def local(i,name):
    d=next(d for d in judgment["context"] if d["display"]==name)
    return dict(index=i,kind="local",slot=d["slot"],name=d["name"],type=d["type"])
application=dict(schema=1,format="leanduet.declaration-application-plan",
    rule="depPremise",path=path,goal=judgment["type"],mode="check",allowHoles=True,
    arguments=[local(0,"P"),local(1,"R"),dict(index=2,kind="hole"),dict(index=3,kind="hole")])
def apply(p):
    return semantic.apply_declaration_plans(source_dep,path,[p])["results"][0]
opened=apply(application)
assert opened["status"]=="blocked" and opened["ir"] is None,opened
first,second=opened["obligations"]
assert first["typeStatus"]=="determined",first
assert second["typeStatus"]=="unresolved" and second["type"] is None,second
assert second["requires"]==[first["id"]],opened
assert second["partialType"][0]=="app" and second["partialType"][2]==["hole",first["id"]],second
assert opened["openApplication"]["holes"]==[first["id"],second["id"]],opened
application["arguments"][2]=local(2,"hp")
part=apply(application)
assert part["status"]=="blocked",part
assert len(part["obligations"])==1 and part["obligations"][0]["typeStatus"]=="determined",part
assert not part["obligations"][0]["requires"],part
assert part["obligations"][0]["choices"][0]["slot"]==local(3,"hr")["slot"],part
application["arguments"][3]=local(3,"hr")
closed=apply(application)
assert closed["status"]=="locally-checked" and not closed["obligations"],closed
print("A dependent hole type becomes determined only after replaying the earlier evidence.")


# The same original hole identities survive a context morphism. The target
# has additional binders and a different selected proof occurrence.
target_source = source_dep.replace("(hr : R hp) : P := hp",
    "(hr : R hp) (hp2 : P) (hr2 : R hp2) : P := hp2")
target_path = "root/body/body/body/body/body/body"
target = semantic.inspect_ir(target_source, target_path)
target_slots = {d["display"]: d["slot"] for d in target["judgment"]["context"]}
mapping = {"P": "P", "R": "R", "hp": "hp2", "hr": "hr2"}
assignments = [{"from": d["slot"], "term": ["local", target_slots[mapping[d["display"]]]]}
               for d in opened["openApplication"]["context"]]
transport_js = """
import fs from 'node:fs';
import {planOpenApplicationSubstitution} from './web/contextual-obligations.mjs';
const {app,holes,target,assignments}=JSON.parse(fs.readFileSync(0,'utf8'));
console.log(JSON.stringify(planOpenApplicationSubstitution(app,holes,target,assignments)));
"""
transport = json.loads(subprocess.check_output(["node","--input-type=module","-e",transport_js],
    input=json.dumps(dict(app=opened["openApplication"],holes=opened["obligations"],
                          target=target,assignments=assignments),ensure_ascii=False),
    cwd=ROOT,text=True,encoding="utf-8"))
assert transport["status"]=="requires-native-check",transport
assert [o["id"] for o in transport["occurrences"]]==[first["id"],second["id"]],transport
assert transport["occurrences"][1]["requires"]==[first["id"]],transport
checked_context=semantic.check_open_context(target_source,target_path,transport)
assert checked_context["status"]=="context-checked" and checked_context["proofChecked"] is False
bad=copy.deepcopy(transport)
bad["assignments"][0]["term"]=["local",target_slots["hp2"]]
stale=copy.deepcopy(transport)
stale["targetContext"]=[]
for invalid in (bad,stale):
    try:
        semantic.check_open_context(target_source,target_path,invalid)
    except ValueError:
        pass
    else:
        raise AssertionError("Ill-typed or stale context morphism was accepted")
print("Open hole identities and dependencies survive a native-checked context morphism; no proof was certified.")


# Native rebuilding is stronger than checking only the context morphism.
# The expected type R ?h must refer to the very same first native hole.
rebuilt=semantic.rebuild_open_occurrence(target_source,target_path,transport)
assert rebuilt["status"]=="open-checked" and rebuilt["proofChecked"] is False
assert rebuilt["holes"]==[first["id"],second["id"]]
assert rebuilt["term"]==transport["term"] and rebuilt["type"]==transport["type"]
wrong_dependency=copy.deepcopy(transport)
wrong_dependency["occurrences"][1]["requires"]=[]
wrong_order=copy.deepcopy(transport)
wrong_order["occurrences"].reverse()
wrong_type=copy.deepcopy(transport)
wrong_type["type"]=["sort",["zero"]]
wrong_shape=copy.deepcopy(transport)
wrong_shape["sourceTerm"]=["local",target_slots["hp"]]
detached=copy.deepcopy(transport)
detached["term"]=["local",target_slots["hp2"]]
for invalid in (wrong_dependency,wrong_order,wrong_type,wrong_shape,detached,bad,stale):
    try:
        semantic.rebuild_open_occurrence(target_source,target_path,invalid)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid native open occurrence was accepted")
print("Native open occurrence reconstruction preserves dependent hole identity without certifying a closed proof.")


# One shared abstract solution can be projected to two actual Lean contexts.
session_js = """
import fs from 'node:fs';
import {sharedObligationSession} from './web/shared-obligation-session.mjs';
const x=JSON.parse(fs.readFileSync(0,'utf8'));
const s=sharedObligationSession(x.app,x.holes);
s.setOccurrence('original',x.original,x.identity);
s.setOccurrence('transported',x.target,x.assignments);
s.setAssignment(x.holes[0].id,['local',x.hp]);
const partial=s.read('transported').plan;
s.setAssignment(x.holes[1].id,['local',x.hr]);
const closed=[s.read('original').plan,s.read('transported').plan];
s.setAssignment(x.holes[0].id,null);
const reopened=s.read('transported').plan;
console.log(JSON.stringify({partial,closed,reopened}));
"""
identity=[dict(from_=d["slot"],term=["local",d["slot"]]) for d in opened["openApplication"]["context"]]
identity=[{"from":d["from_"],"term":d["term"]} for d in identity]
original=semantic.inspect_ir(source_dep,path)
session=json.loads(subprocess.check_output(["node","--input-type=module","-e",session_js],
 input=json.dumps(dict(app=opened["openApplication"],holes=opened["obligations"],
 original=original,target=target,identity=identity,assignments=assignments,
 hp=local(2,"hp")["slot"],hr=local(3,"hr")["slot"]),ensure_ascii=False),
 cwd=ROOT,text=True,encoding="utf-8"))
partial_check=semantic.rebuild_open_occurrence(target_source,target_path,session["partial"])
assert partial_check["holes"]==[second["id"]],partial_check
for src,p,plan in [(source_dep,path,session["closed"][0]),(target_source,target_path,session["closed"][1])]:
    checked=semantic.rebuild_open_occurrence(src,p,plan)
    assert checked["status"]=="closed-term-checked" and not checked["holes"] and not checked["proofChecked"],checked
reopened=semantic.rebuild_open_occurrence(target_source,target_path,session["reopened"])
assert reopened["holes"]==[first["id"],second["id"]],reopened
bad_solution=copy.deepcopy(session["closed"][1])
bad_solution["solutions"][0]["sourceTerm"]=["local",local(1,"R")["slot"]]
try:
    semantic.rebuild_open_occurrence(target_source,target_path,bad_solution)
except ValueError:
    pass
else:
    raise AssertionError("Ill-typed shared solution accepted")
print("Explicit shared solutions propagate and retract across two native contexts.")
