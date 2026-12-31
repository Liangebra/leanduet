"""Native object construction, dependent presuppositions and evidence identity."""
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from semantic import object_obligations, inspect_ir

def check(source,path,rule,expected,objects,good,bad):
    original=inspect_ir(source,path)["judgment"]
    ctx=original["context"]
    slot=lambda name: next(d["slot"] for d in ctx if d["display"]==name)
    opened=object_obligations(source,path,rule,expected,objects)
    assert opened["status"]=="blocked" and opened["judgment"] is None,opened
    assert len(opened["obligations"])==1,opened
    obligation=opened["obligations"][0]
    assert obligation["type"] is not None,opened
    assert {d["slot"] for d in obligation["choices"]}=={slot(good[0]),slot(good[1])},opened
    checked=[]
    for name in good:
        r=object_obligations(source,path,rule,expected,objects,[name])
        assert r["status"]=="locally-checked" and not r["obligations"],r
        j=r["judgment"]
        assert j["kind"]=="expression" and j["roundTrip"]["freshContextChecked"],r
        head=j["term"];args=[]
        while head[0]=="app":
            args.insert(0,head[2]);head=head[1]
        assert args[obligation["index"]]==["local",slot(name)],r
        checked.append(j["term"])
    assert checked[0]!=checked[1],"Proof irrelevance must not erase selected evidence"
    try:
        r=object_obligations(source,path,rule,expected,objects,[bad])
    except ValueError:
        pass
    else:
        assert r["status"]!="locally-checked",r
    print(rule, "obligation:",obligation["display"])

check(
    "theorem finConstruction (n i : Nat) (h h2 : i < n) (wrong : True) : True := True.intro\n",
    "root/body/body/body/body/body","Fin.mk","Fin n",["i"],["h","h2"],"wrong")
check(
    "theorem arrayConstruction (xs : Array Nat) (i : Nat) (h h2 : i < xs.size) (wrong : True) : True := True.intro\n",
    "root/body/body/body/body/body","GetElem.getElem","Nat",["xs","i"],["h","h2"],"wrong")

# Do not invent an index bound when the original context has no such evidence.
r=object_obligations("theorem noBound (n i : Nat) : True := True.intro\n",
    "root/body/body","Fin.mk","Fin n",["i"])
assert r["status"]=="blocked" and r["judgment"] is None and r["obligations"][0]["choices"]==[],r
print("Object construction conditions are recovered from native declarations without proof search.")
