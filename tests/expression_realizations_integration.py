"""Actual Lean goal -> compositional notation -> elaborated goal."""
import json
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from semantic import declaration_signatures, extract, inspect_ir

project=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else None
names=["Eq","And","Or","Inter.inter","Union.union","Set.preimage","Set.image","Exists"]

def walk(n):
    yield n
    for c in n["children"]:
        yield from walk(c)

def node(script,payload):
    return json.loads(subprocess.run(["node","--input-type=module","-e",script],
        input=json.dumps(payload),text=True,encoding="utf-8",capture_output=True,check=True,cwd=ROOT).stdout)

def check(source,expected_ops,wrong,expected_status="exact-structure",extra_names=(), expected_batches=None):
    path=next(n["path"] for n in walk(extract(source,project)["tree"]) if n.get("term")=="h" and n["kind"]=="hypothesis")
    ir=inspect_ir(source,path,project=project)
    inventory=declaration_signatures([*names,*extra_names],project=project,source=source)
    recovered=node("""
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {recoverExpressionFormula,recoverExpressionFormulaFromEnvironment} from './web/expression-realizations.mjs';
const {ir,inventory,expected_batches}=JSON.parse(fs.readFileSync(0,'utf8'));
const queries=[];
const response=names=>({...inventory,entries:names.map(name=>inventory.entries.find(e=>e.name===name))});
const lazy=await recoverExpressionFormulaFromEnvironment(ir,async names=>{
  assert.ok(names.length);
  assert.ok(names.every(name=>!queries.flat().includes(name)));
  queries.push(names);
  return response(names);
});
assert.deepEqual(lazy,recoverExpressionFormula(ir,inventory));
if(expected_batches){
  assert.deepEqual(queries,expected_batches);
  const limited=[];
  await assert.rejects(recoverExpressionFormulaFromEnvironment(ir,async names=>{
    limited.push(names);
    return response(names);
  },{maxDeclarations:2}),/budget exhausted/);
  assert.deepEqual(limited,[expected_batches[0]],'an over-budget batch must not be sent');
  await assert.rejects(recoverExpressionFormulaFromEnvironment(ir,async names=>{
    const batch=response(names);
    return {...batch,entries:[...batch.entries].reverse()};
  }),/Unexpected declaration inventory response/);
}
if(queries.flat().length>1)await assert.rejects(recoverExpressionFormulaFromEnvironment(ir,async names=>response(names),
  {maxDeclarations:1}),/budget exhausted/);
console.log(JSON.stringify(lazy));
""",dict(ir=ir,inventory=inventory,expected_batches=expected_batches))
    def operations(p):
        if p["kind"] in ("operation","named-application"):
            yield p["declaration"]
            for child in p["operands"]:
                yield from operations(child)
        elif p["kind"]=="application":
            for child in p["operands"]:
                yield from operations(child)
        elif p["kind"]=="quantifier":
            if "declaration" in p:
                yield p["declaration"]
            yield from operations(p["domain"])
            yield from operations(p["body"])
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
    assert result["status"]==expected_status,result
    other=inspect_ir(source,path,wrong,project)
    result=node(script,dict(ir=ir,candidate=other))
    assert result["status"] not in ("exact-structure","alpha-equivalent-structure"),result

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
    source="""theorem formula_demo (P Q : Prop) (x : Nat)
    (h : (Nat.succ x = x) ∧ (P ∨ Q) ∧ (Nat.succ x = x)) :
    (Nat.succ x = x) ∧ (P ∨ Q) ∧ (Nat.succ x = x) := h
"""
    check(source,["And","Eq","Or","Nat.succ"],"x = x",extra_names=["Nat.succ"],
          expected_batches=[["And"],["Eq","Or"],["Nat.succ"]])
    # A genuine dependent proposition: the inner domain depends on the outer
    # variable. The family and relation are local functions, not named macros.
    source="""theorem formula_demo (X : Type) (Y : X → Type)
    (R : (x : X) → Y x → Prop)
    (h : ∀ x : X, ∃ y : Y x, R x y) :
    ∀ x : X, ∃ y : Y x, R x y := h
"""
    check(source,["Exists"],"∀ x : X, ∀ y : Y x, R x y")
    # The inner x shadows a free local that is used in the same proposition.
    # The binder spelling is not identity.
    source="""theorem formula_demo (X : Type) (x : X) (R : X → X → Prop)
    (h : R x x ∧ (∀ y : X, ∃ x : X, R y x)) :
    R x x ∧ (∀ y : X, ∃ x : X, R y x) := h
"""
    check(source,["And","Exists"],"R x x ∧ (∀ y : X, ∃ z : X, R z y)","alpha-equivalent-structure")
    source="""theorem formula_demo (X : Type) (f : X → X) (P : X → Prop)
    (h : ∀ x : X, P (f x)) :
    ∀ x : X, P (f x) := h
"""
    check(source,[],"∀ x : X, P x")
    # Arbitrary source-local declarations must work without a per-rule entry.
    source="""def duetPred {A : Type} (f : A → A) (x : A) : Prop := f x = x
theorem formula_demo (X : Type) (f : X → X) (x : X) (h : duetPred f x) :
    duetPred f x := h
"""
    check(source,["duetPred"],"f x = x","exact-structure",["duetPred"])
    source="""theorem formula_demo (x : Nat) (h : Nat.succ x = x) : Nat.succ x = x := h
"""
    check(source,["Eq","Nat.succ"],"x = x","exact-structure",["Nat.succ"])
if project:
    source="""import Mathlib.Topology.Compactness.Compact
theorem formula_demo (X : Type) [TopologicalSpace X] (s : Set X)
    (h : IsCompact s) : IsCompact s := h
"""
    check(source,["IsCompact"],"True","exact-structure",["IsCompact"])
print("Compositional notation, scoped expressions and unregistered declarations recovered and re-elaborated.")
