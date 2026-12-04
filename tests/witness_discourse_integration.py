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
assert any(j["term"]==original["term"] for j in result["candidates"]),result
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
