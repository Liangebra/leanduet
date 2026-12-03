"""Actual Lean goal -> compositional notation -> elaborated goal."""
import json
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from semantic import declaration_signatures, extract, inspect_ir

project=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else None
names=["Eq","And","Or","Inter.inter","Union.union","Set.preimage","Set.image"]

def walk(n):
    yield n
    for c in n["children"]:
        yield from walk(c)

def node(script,payload):
    return json.loads(subprocess.run(["node","--input-type=module","-e",script],
        input=json.dumps(payload),text=True,encoding="utf-8",capture_output=True,check=True,cwd=ROOT).stdout)

def check(source,expected_ops,wrong):
    path=next(n["path"] for n in walk(extract(source,project)["tree"]) if n.get("term")=="h" and n["kind"]=="hypothesis")
    ir=inspect_ir(source,path,project=project)
    inventory=declaration_signatures(names,project=project,source=source)
    recovered=node("""
import fs from 'node:fs';
import {recoverExpressionFormula} from './web/expression-realizations.mjs';
const {ir,inventory}=JSON.parse(fs.readFileSync(0,'utf8'));
console.log(JSON.stringify(recoverExpressionFormula(ir,inventory)));
""",dict(ir=ir,inventory=inventory))
    def operations(p):
        if p["kind"]=="operation":
            yield p["declaration"]
            for child in p["operands"]:
                yield from operations(child)
    assert set(operations(recovered["projection"]))==set(expected_ops),recovered
    assert recovered["projection"]["native"]==ir["judgment"]["type"],recovered
    candidate=inspect_ir(source,path,recovered["lean"],project)
    script="""
import fs from 'node:fs';
import {checkExpressionRealization} from './web/expression-realizations.mjs';
const {ir,candidate}=JSON.parse(fs.readFileSync(0,'utf8'));
console.log(JSON.stringify(checkExpressionRealization(ir,candidate)));
"""
    result=node(script,dict(ir=ir,candidate=candidate))
    assert result["status"]=="exact-structure",result
    other=inspect_ir(source,path,wrong,project)
    result=node(script,dict(ir=ir,candidate=other))
    assert result["status"]!="exact-structure",result

if project:
    source="""import Mathlib.Topology.Compactness.Compact
theorem formula_demo (X Y : Type) (f : X → Y) (A B : Set Y)
    (h : f ⁻¹' (A ∩ B) = (f ⁻¹' A) ∩ (f ⁻¹' B)) :
    f ⁻¹' (A ∩ B) = (f ⁻¹' A) ∩ (f ⁻¹' B) := h
"""
    check(source,["Eq","Set.preimage","Inter.inter"],"f ⁻¹' (A ∪ B) = (f ⁻¹' A) ∩ (f ⁻¹' B)")
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as tmp:
        p=Path(tmp)/"Preimage.lean"
        p.write_text("""import Mathlib.Topology.Compactness.Compact
theorem preimage_inter_demo (X Y : Type) (f : X → Y) (A B : Set Y) :
    f ⁻¹' (A ∩ B) = (f ⁻¹' A) ∩ (f ⁻¹' B) := by
  ext x
  rfl
""",encoding="utf-8")
        subprocess.run(["lake","env","lean",str(p)],cwd=project,check=True)
else:
    source="theorem formula_demo (P Q R : Prop) (h : (P ∧ Q) ∨ R) : (P ∧ Q) ∨ R := h\n"
    check(source,["And","Or"],"(Q ∧ P) ∨ R")
print("Compositional notation recovered and re-elaborated in the original native context.")
