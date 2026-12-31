"""Exercise a new document through the shared native checker with no seed theorem."""
import copy
import json
from pathlib import Path
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import semantic
import server

js = """
import fs from 'node:fs';
import {nativeDraftPlan,nativeDraftResult} from './web/document-compiler.mjs';
const {source,checked,choice}=JSON.parse(fs.readFileSync(0,'utf8'));
const plan=nativeDraftPlan(source);
console.log(JSON.stringify(checked?nativeDraftResult(source,plan,checked,choice):plan));
"""
def browser(source, checked=None, choice=None):
    return json.loads(subprocess.check_output(["node","--input-type=module","-e",js],
        input=json.dumps(dict(source=source,checked=checked,choice=choice),ensure_ascii=False),
        cwd=ROOT,text=True,encoding="utf-8"))

source = r"""**定理** nativeDraftConjunction
给定 P：$Prop$。
给定 Q：$Prop$。
假设 hp：$P$。
假设 hq：$Q$。
证明目标：$P \land Q$。

**证明**
由 $P$ 且 $Q$，得 $P \land Q$。
"""
plan=browser(source)
assert plan and plan["mode"]=="passage",plan
checked=semantic.draft_discourse(plan)
assert checked["complete"] and checked["candidates"],checked
for j in checked["candidates"]:
    assert [d["display"] for d in j["context"]]==["P","Q","hp","hq"],j
    assert j["roundTrip"]["freshContextChecked"],j
choice=next(i for i,j in enumerate(checked["candidates"]) if "hp" in j["termDisplay"] and "hq" in j["termDisplay"])
result=browser(source,checked,choice)
assert result["readyToLoad"] and result["nativeDraft"],result
view=result["nativeOccurrences"]
assert view["status"]=="projected" and view["nodes"]>=3,view
assert {d["display"] for d in view["dependencies"]}=={"P","Q","hp","hq"},view
assert view["ir"]["root"]["judgment"]["term"]==checked["candidates"][choice]["term"]
# A graph from another candidate must never silently replace selected evidence.
tampered=copy.deepcopy(checked)
tampered["projections"][choice]["ir"]["root"]["judgment"]["term"]=["local",999999]
try:
    browser(source,tampered,choice)
except subprocess.CalledProcessError:
    pass
else:
    raise AssertionError("Malformed shared proof structure accepted")
# An unavailable bounded projection is distinct from an invalid proof.
opaque=copy.deepcopy(checked)
opaque["projections"][choice]={"status":"unavailable","ir":None}
without_view=browser(source,opaque,choice)
assert without_view["readyToLoad"] and without_view["nativeOccurrences"]["status"]=="unavailable"
assert result["verification"]["status"]=="not_checked"
assert server.check_source_with_axioms(result["candidateSource"],[plan["name"]])["status"]=="passed",result
for step in result["steps"]:
    span=step["leanRange"]
    assert result["candidateSource"].encode()[span["startByte"]:span["endByte"]].decode()==step["leanExcerpt"]
missing=copy.deepcopy(plan)
missing["bindings"].pop()
blocked=semantic.draft_discourse(missing)
assert not blocked["complete"] and not blocked["candidates"],blocked
assert not browser(source,blocked)["readyToLoad"]

# Distinct proof occurrences with the same type must not be merged.
ambiguous=copy.deepcopy(plan)
ambiguous["bindings"]=[dict(name="P",kind="given",type="Prop"),
                       dict(name="hp",kind="assume",type="P"),
                       dict(name="hq",kind="assume",type="P")]
ambiguous["goal"]="P ∧ P"
ambiguous["request"]={"steps":[{"rule":"And.intro","premises":[
    {"kind":"formula","text":"P"},{"kind":"formula","text":"P"}],"conclusion":"P ∧ P"}]}
a=semantic.draft_discourse(ambiguous)
assert len({json.dumps(j["term"]) for j in a["candidates"]})>=2,a

# Native dependent witness continuation, without an existing proof or a fake
# goal assumption. Reconstruction must close over the actual witness.
witness=dict(name="nativeDraftWitness",imports=[],bindings=[
    dict(name="P",kind="given",type="Nat → Prop"),
    dict(name="h",kind="assume",type="∃ n : Nat, P n")],
    goal="∃ m : Nat, P m ∧ P m",mode="witness",request={
    "source":"h","witness":"n","propertyName":"hp","property":"P n",
    "steps":[{"premises":[{"kind":"formula","text":"P n"},{"kind":"formula","text":"P n"}],
              "conclusion":"P n ∧ P n","rule":"And.intro"},
             {"premises":[{"kind":"previous-conclusion"}],"conclusion":"∃ m : Nat, P m ∧ P m",
              "rule":"Exists.intro","objects":["n"]}]})
w=semantic.draft_discourse(witness)
assert w["complete"] and w["candidates"],w
assert all([d["display"] for d in j["context"]]==["P","h"] for j in w["candidates"]),w
assert any(p["status"]=="projected" for p in w["projections"]),w
wrong=copy.deepcopy(witness)
wrong["request"]["property"]="P 0"
try:
    semantic.draft_discourse(wrong)
except ValueError:
    pass
else:
    raise AssertionError("Mismatched dependent witness was accepted")
# No goal proof exists in this context; merely naming it cannot establish it.
bad=copy.deepcopy(plan)
bad["bindings"]=[dict(name="P",kind="given",type="Prop"),dict(name="Q",kind="given",type="Prop")]
assert not semantic.draft_discourse(bad)["complete"]
print("New draft contexts use the native solver without seed proofs, preserve identity and independently check exported Lean.")

# The initial telescope and goal introductions are different scopes.
intro=dict(name="nativeDraftIntro",imports=[],bindings=[
    dict(name="P",kind="given",type="Nat → Prop")],
    goal="∀ n : Nat, P n → P n ∧ P n",mode="intro",request={
    "introductions":[dict(kind="arbitrary",name="n",type="Nat"),
                     dict(kind="assume",name="hp",type="P n")],
    "steps":[dict(rule="And.intro",premises=[
        dict(kind="formula",text="P n"),dict(kind="formula",text="P n")],conclusion="P n ∧ P n")]})
i=semantic.draft_discourse(intro)
assert i["complete"] and i["candidates"],i
assert all([d["display"] for d in j["context"]]==["P"] and j["term"][0]=="lambda" for j in i["candidates"]),i
assert any(p["status"]=="projected" and p["ir"]["root"]["kind"]=="lambda" for p in i["projections"]),i
wrong=copy.deepcopy(intro)
wrong["request"]["introductions"][0]["type"]="Bool"
try:
    semantic.draft_discourse(wrong)
except ValueError:
    pass
else:
    raise AssertionError("A mismatched universal introduction was accepted")
print("Dependent introductions use the native goal and discharge their local context.")

# Compare the same explicit application reconstructed from the independently
# elaborated exported Lean declaration. A matching type alone is insufficient.
native=semantic.inspect_recursive_proof(result["candidateSource"],"root/body/body/body/body")
check_code="""
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {reconstructProofIR} from './web/recursive-proof-ir.mjs';
import {proofDependencies} from './web/proof-context-transport.mjs';
const {draft,native}=JSON.parse(fs.readFileSync(0,'utf8'));
assert.deepEqual(reconstructProofIR(draft).term,reconstructProofIR(native).term);
assert.deepEqual(proofDependencies(draft).map(d=>d.display),proofDependencies(native).map(d=>d.display));
"""
subprocess.run(["node","--input-type=module","-e",check_code],
    input=json.dumps(dict(draft=view["ir"],native=native)),cwd=ROOT,
    text=True,encoding="utf-8",check=True)
print("Existing Lean and newly authored mathematical documents share exact native occurrence reconstruction.")
