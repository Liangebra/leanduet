"""Scoped native existential elimination, using the ordinary discourse engine."""
import json
from pathlib import Path
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from semantic import witness_discourse, inspect_ir

source = """theorem witnessDemo (P Q : Prop) (h : ∃ n : Nat, P) (hq : Q) : P ∧ Q :=
  Exists.elim h (fun n hp => And.intro hp hq)
"""
path = "root/body/body/body/body"
original = inspect_ir(source,path)["judgment"]
text = r"由 h，取 $n$，使 $P$，记证据为 hp。由 $P$ 且 $Q$，得 $P \land Q$。"
script = """
import fs from 'node:fs';
import {parseWitnessDiscourse} from './web/math-discourse.mjs';
console.log(JSON.stringify(parseWitnessDiscourse(fs.readFileSync(0,'utf8'))));
"""
request=json.loads(subprocess.run(["node","--input-type=module","-e",script],
    input=text,text=True,encoding="utf-8",cwd=ROOT,stdout=subprocess.PIPE,check=True).stdout)
result=witness_discourse(source,path,request)
assert result["complete"] and result["candidates"],result
assert all(j["context"]==original["context"] and j["type"]==original["type"]
           and j["roundTrip"]["freshContextChecked"] for j in result["candidates"]),result
assert all(not any(d["display"] in ("n","hp") for d in j["context"]) for j in result["candidates"]),result
def spine(t):
    args=[]
    while t[0]=="app":
        args.insert(0,t[2]);t=t[1]
    return t,args
head,args=spine(original["term"])
assert any(spine(j["term"])[0]==head and spine(j["term"])[1][-2]==args[-2] for j in result["candidates"]),result
branch=result["branch"]["steps"][0]
assert any(d["name"]==[[],"str","hp"] for d in branch["premiseDomains"][0]),branch

def rejects(r):
    try:
        witness_discourse(source,path,r)
    except ValueError:
        return
    raise AssertionError("Invalid witness request accepted")

rejects({**request,"source":"hq"})
rejects({**request,"property":"Q"})
rejects({**request,"witness":"hq"})
# An unproved branch cannot export a closed proof.
failed=witness_discourse(source,path,{**request,"steps":[{"premises":[{"kind":"formula","text":"False"},{"kind":"formula","text":"Q"}],"conclusion":"P ∧ Q"}]})
assert not failed["complete"] and not failed["candidates"],failed
print("Scoped existential elimination preserves the actual outer judgment and rejects invalid witnesses.")


# The witness's property genuinely depends on the introduced object.
# An incorrect asserted property cannot be admitted as a local hypothesis.
dependent = """theorem dependentWitness (P : Nat → Prop) (h : ∃ n : Nat, P n) : ∃ n : Nat, P n ∧ P n :=
  Exists.elim h (fun n hp => Exists.intro n (And.intro hp hp))
"""
req = {"source":"h","witness":"n","propertyName":"hp","property":"P n",
       "steps":[{"premises":[{"kind":"formula","text":"P n"},{"kind":"formula","text":"P n"}],"conclusion":"P n ∧ P n"},
                {"premises":[{"kind":"previous-conclusion"}],"conclusion":"∃ m : Nat, P m ∧ P m","rule":"Exists.intro","objects":["n"]}]}
result = witness_discourse(dependent,"root/body/body",req)
assert result["complete"],result
original = inspect_ir(dependent,"root/body/body")["judgment"]
assert all(j["context"]==original["context"] and j["type"]==original["type"] for j in result["candidates"]),result
try:
    witness_discourse(dependent,"root/body/body",{**req,"property":"P 0"})
except ValueError:
    pass
else:
    raise AssertionError("Dependent witness property mismatch was accepted")
print("Dependent witness predicates are instantiated and the closed result has no escaping local witness.")


# The actual goal dictates the type of an arbitrary object and an assumption.
from semantic import intro_discourse
source = """theorem introDemo (P : Nat → Prop) : ∀ n : Nat, P n → P n ∧ P n :=
  fun n hp => And.intro hp hp
"""
path = "root/body"
req = {"introductions":[{"kind":"arbitrary","name":"n","type":"Nat"},
                         {"kind":"assume","name":"hp","type":"P n"}],
       "steps":[{"premises":[{"kind":"formula","text":"P n"},{"kind":"formula","text":"P n"}],
                 "conclusion":"P n ∧ P n"}]}
result = intro_discourse(source,path,req)
original = inspect_ir(source,path)["judgment"]
assert result["complete"],result
assert all(j["context"]==original["context"] and j["type"]==original["type"]
           and j["term"][0]=="lambda" and j["roundTrip"]["freshContextChecked"]
           for j in result["candidates"]),result
for wrong in [
    [{"kind":"arbitrary","name":"n","type":"Bool"},req["introductions"][1]],
    [req["introductions"][0],{"kind":"assume","name":"hp","type":"True"}],
    [{"kind":"assume","name":"n","type":"Nat"},req["introductions"][1]]
]:
    try:
        intro_discourse(source,path,{**req,"introductions":wrong})
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid introduction accepted")
print("Dependent universal and implication introduction closes the native outer judgment.")

# The same native application must accept an explicit dependent argument
# and reject an unrelated object; it may not infer a different predicate
# merely to accommodate the supplied proof.
from semantic import discourse_passage
fixed = """theorem fixedWitness (P : Nat → Prop) (n m : Nat) (hp : P n) : ∃ k : Nat, P k :=
  Exists.intro n hp
"""
fixed_path = "root/body/body/body/body"
step = {"premises":[{"kind":"formula","text":"P n"}],
        "conclusion":"∃ k : Nat, P k","rule":"Exists.intro","objects":["n"]}
valid = discourse_passage(fixed,fixed_path,[step])
assert valid["complete"] and valid["steps"][0]["candidates"],valid
invalid = discourse_passage(fixed,fixed_path,[{**step,"objects":["m"]}])
assert not invalid["complete"] and not invalid["steps"][0]["candidates"],invalid
print("Expected-result constraints preserve the selected witness and reject mismatched dependent evidence.")
