import json
"""Actual Lean extraction smoke test; requires the pinned Lean toolchain."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from semantic import extract, infer_chain, factor_preview
source = """theorem composition (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R := by
  intro hp
  exact hqr (hpq hp)
"""
r=extract(source)
assert r["schema"]==1 and r["declaration"]=="composition",r
def walk(n):
    yield n
    for c in n["children"]:
        yield from walk(c)
nodes=list(walk(r["tree"]))
assert any(n["kind"]=="assume" for n in nodes),nodes
assert any(n["kind"]=="apply" and "hqr" in n.get("reference","") for n in nodes),nodes
assert any(n["kind"]=="apply" and "hpq" in n.get("reference","") for n in nodes),nodes
print("Actual elaborated proof term extracted:",len(nodes),"nodes")

contradiction_source = """theorem intuitionistic_negation_elimination (P : Prop) (hp : P) (hnot : ¬ P) : False := by
  exact hnot hp
"""
contradiction_result=extract(contradiction_source)
assert contradiction_result["declaration"]=="intuitionistic_negation_elimination",contradiction_result
ex_falso_source = """theorem intuitionistic_contradiction_elimination (P Q : Prop) (hp : P) (hnot : ¬ P) : Q := by
  exact False.elim (hnot hp)
"""
ex_falso_result=extract(ex_falso_source)
assert ex_falso_result["declaration"]=="intuitionistic_contradiction_elimination",ex_falso_result
print("Lean independently elaborated negation elimination and subsequent intuitionistic ex falso")

# Proposition-valued `have` is represented by Lean's `letFun` application,
# while the reader exposes its continuation as a virtual local-scope node.
local_lemma_source = """theorem local_lemma_path_demo (Q R : Prop) (hq : Q) (gr : Q → R) : R := by
  have localQ : Q := hq
  exact gr localQ
"""
local_lemma_tree = extract(local_lemma_source)["tree"]
local_lemma_nodes = list(walk(local_lemma_tree))
local_lemma_target = next(
    node for node in local_lemma_nodes
    if node.get("kind") == "apply" and node.get("reference", "").endswith("gr")
)
assert any(node.get("kind") == "let" and node.get("binder") == "localQ"
           for node in local_lemma_nodes), local_lemma_nodes
local_lemma_steps = [
    {"kind":"local-lemma", "name":"localQ2", "type":"Q", "subgoals":[
        {"id":"proof", "goal":"Q", "steps":[{"kind":"conclude", "type":"Q", "application":"hq"}]}
    ]},
    {"kind":"conclude", "type":"R", "application":"gr localQ2"},
]
local_lemma_result = infer_chain(local_lemma_source, local_lemma_target["path"], local_lemma_steps)
assert local_lemma_result["status"] == "inferred", local_lemma_result
assert "have localQ2 : Q := by" in local_lemma_result["term"], local_lemma_result
local_lemma_factor = factor_preview(local_lemma_source, local_lemma_target["path"])
assert local_lemma_factor["standaloneChecked"] and local_lemma_factor["lemmaShapePreserved"], local_lemma_factor
print("Lean rebuilt and factored a local lemma through its virtual let-body source path")

# Negation introduction is intuitionistic: assume P and close False using a
# supplied P -> False premise; the generated term contains no classical axiom.
negation_source = "theorem structured_negation_intro : ∀ P : Prop, ¬ P → ¬ P := by\n  intro P h\n  exact h"
negation_steps = [
    {"kind":"introduce","name":"P","type":"Prop"},
    {"kind":"assume","name":"hnp","type":"(¬ P)"},
    {"kind":"assume","name":"hp","type":"P"},
    {"kind":"conclude","type":"False","application":"hnp hp"},
]
negation_result = infer_chain(negation_source, "root", negation_steps)
assert negation_result["status"] == "inferred", negation_result
assert "intro hp" in negation_result["term"], negation_result["term"]
assert "Classical.byContradiction" not in negation_result["term"], negation_result["term"]
print("Lean checked intuitionistic negation introduction without a classical principle")

# These structured operations use the same scoped child-goal contract as the
# browser draft. infer_chain rebuilds each candidate inside the selected Lean
# theorem, so success below is an independent Lean elaboration check.

def operation_plan(kind, target, logic, closure_kind, closure_name, subgoals, **fields):
    plan = {
        "kind": kind, "parentGoal": target, "logic": logic,
        "closure": {"kind": closure_kind, "name": closure_name},
        "subgoals": subgoals,
    }
    plan.update(fields)
    return plan

def operation_step(kind, target, plan, children, **fields):
    step = {"kind": kind, "type": target, "goalOperation": plan, "subgoals": children}
    step.update(fields)
    return step

def check_operation(source, step, fragments, required_context=()):
    # The operation replaces one proof occurrence at its actual Lean scope.
    # A theorem-level root may be a lambda over its binders, so selecting root
    # for a proposition that refers to those binders loses the local context.
    path = "root"
    if required_context:
        target = step["type"]
        context = set(required_context)
        nodes = list(walk(extract(source)["tree"]))
        scoped = [
            node for node in nodes
            if node.get("editable")
            and node.get("kind") not in ("hypothesis", "witness")
            and context.issubset({entry.get("name") for entry in node.get("scope", [])})
        ]
        candidates = [node for node in scoped if node.get("type") == target]
        if not candidates:
            # Lean may omit an implicit domain in pretty-printed Exists types.
            # Locate the source constructor and let replacement elaboration
            # check definitional equality of the requested parent goal.
            closure_name = step.get("goalOperation", {}).get("closure", {}).get("name")
            candidates = [node for node in scoped if node.get("reference") == closure_name]
        assert candidates, (target, required_context, nodes)
        # Prefer the innermost proof occurrence, then let Lean check its type.
        path = max(candidates, key=lambda node: len(node.get("path", "")))["path"]
    result = infer_chain(source, path, [step])
    assert result["status"] == "inferred", result
    assert result["bindings"] == [], result
    for fragment in fragments:
        assert fragment in result["term"], result["term"]
    return result

and_goal = "P ∧ Q"
and_plan = operation_plan("conjunction-introduction", and_goal, "intuitionistic",
    "constructor", "And.intro", [
        {"id":"first","goal":"P","contextDelta":[]},
        {"id":"second","goal":"Q","contextDelta":[]},
    ])
check_operation(
    "theorem structured_and (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by\n  exact ⟨hp,hq⟩",
    operation_step("and-intro", and_goal, and_plan, [
        {"id":"first","goal":"P","steps":[{"kind":"conclude","type":"P","application":"hp"}]},
        {"id":"second","goal":"Q","steps":[{"kind":"conclude","type":"Q","application":"hq"}]},
    ]),
    ["constructor", "exact hp", "exact hq"],
    required_context=["P", "Q", "hp", "hq"],
)

iff_goal = "P ↔ Q"
iff_plan = operation_plan("iff-introduction", iff_goal, "intuitionistic",
    "constructor", "Iff.intro", [
        {"id":"forward","goal":"(P → Q)","contextDelta":[]},
        {"id":"reverse","goal":"(Q → P)","contextDelta":[]},
    ])
check_operation(
    "theorem structured_iff (P Q : Prop) (hpq : P → Q) (hqp : Q → P) : P ↔ Q := by\n  exact ⟨hpq,hqp⟩",
    operation_step("iff-intro", iff_goal, iff_plan, [
        {"id":"forward","goal":"(P → Q)","steps":[
            {"kind":"introduce","name":"hp","type":"P"},
            {"kind":"conclude","type":"Q","application":"hpq hp"},
        ]},
        {"id":"reverse","goal":"(Q → P)","steps":[
            {"kind":"introduce","name":"hq","type":"Q"},
            {"kind":"conclude","type":"P","application":"hqp hq"},
        ]},
    ]),
    ["constructor", "exact hpq hp", "exact hqp hq"],
    required_context=["P", "Q", "hpq", "hqp"],
)

classical_goal = "P"
classical_plan = operation_plan("classical-reductio", classical_goal, "classical",
    "classical-principle", "Classical.byContradiction", [
        {"id":"contradiction","goal":"False","contextDelta":[
            {"name":"hnot","type":"(¬ P)","kind":"classical-assumption"},
        ]},
    ])
check_operation(
    "theorem structured_classical (P : Prop) (hnn : ¬ ¬ P) : P := by\n  exact Classical.byContradiction (fun h => hnn h)",
    operation_step("classical-reductio", classical_goal, classical_plan, [
        {"id":"contradiction","goal":"False","steps":[
            {"kind":"conclude","type":"False","application":"hnn hnot"},
        ]},
    ], assumptionName="hnot", assumptionType="(¬ P)"),
    ["Classical.byContradiction", "intro hnot", "hnn hnot"],
    required_context=["P", "hnn"],
)

exists_goal = "∃ n : Nat, n = 0"
exists_plan = operation_plan("existential-introduction", exists_goal, "dependent-function",
    "constructor", "Exists.intro", [
        {"id":"witness-property","goal":"x = 0","contextDelta":[]},
    ], witness="x", witnessId="context:x")
check_operation(
    "theorem structured_exists (x : Nat) (hx : x = 0) : ∃ n : Nat, n = 0 := by\n  exact ⟨x,hx⟩",
    operation_step("exists-intro", exists_goal, exists_plan, [
        {"id":"witness-property","goal":"x = 0","steps":[
            {"kind":"conclude","type":"x = 0","application":"hx"},
        ]},
    ], witness="x"),
    ["refine ⟨x, ?_⟩", "show x = 0", "exact hx"],
    required_context=["x", "hx"],
)

induction_goal = "∀ n : Nat, n + 0 = n"
induction_plan = operation_plan("nat-induction", induction_goal, "inductive",
    "recursor", "Nat.rec", [
        {"id":"base","goal":"0 + 0 = 0","contextDelta":[]},
        {"id":"successor","goal":"(k + 1) + 0 = k + 1","contextDelta":[
            {"name":"k","type":"Nat","kind":"induction-variable"},
            {"name":"ih","type":"k + 0 = k","kind":"induction-hypothesis"},
        ]},
    ], inductionVariable="n", stepName="k", inductionHypothesisName="ih")
check_operation(
    "theorem structured_nat_induction : ∀ n : Nat, n + 0 = n := by\n  intro n\n  induction n with\n  | zero => rfl\n  | succ k ih => simpa using congrArg Nat.succ ih",
    operation_step("nat-induction", induction_goal, induction_plan, [
        {"id":"base","goal":"0 + 0 = 0","steps":[
            {"kind":"conclude","type":"0 + 0 = 0","application":"rfl"},
        ]},
        {"id":"successor","goal":"(k + 1) + 0 = k + 1","steps":[
            {"kind":"conclude","type":"(k + 1) + 0 = k + 1","application":"congrArg (Nat.succ) ih"},
        ]},
    ], inductionVariable="n"),
    ["induction n with", "exact rfl", "change k + 0 = k at ih", "congrArg (Nat.succ) ih"],
)

# Lean must reject a false scope claim even when the supplied child proof
# could avoid using the claimed induction hypothesis.
wrong_ih_plan = {**induction_plan, "subgoals":[
    induction_plan["subgoals"][0],
    {**induction_plan["subgoals"][1], "contextDelta":[
        induction_plan["subgoals"][1]["contextDelta"][0],
        {**induction_plan["subgoals"][1]["contextDelta"][1], "type":"True"},
    ]},
]}
wrong_ih_step = operation_step("nat-induction", induction_goal, wrong_ih_plan, [
    {"id":"base","goal":"0 + 0 = 0","steps":[
        {"kind":"conclude","type":"0 + 0 = 0","application":"rfl"},
    ]},
    {"id":"successor","goal":"(k + 1) + 0 = k + 1","steps":[
        {"kind":"conclude","type":"(k + 1) + 0 = k + 1","application":"congrArg (Nat.succ) ih"},
    ]},
], inductionVariable="n")
try:
    infer_chain(
        "theorem structured_nat_induction : ∀ n : Nat, n + 0 = n := by\n  intro n\n  induction n with\n  | zero => rfl\n  | succ k ih => simpa using congrArg Nat.succ ih",
        "root", [wrong_ih_step],
    )
except ValueError as error:
    assert "Lean semantic check failed" in str(error), error
else:
    raise AssertionError("Lean accepted an induction scope with a false hypothesis type")
print("Lean rejected a false induction-hypothesis scope annotation")
print("Lean independently elaborated conjunction, equivalence, explicit classical reductio, existential introduction, and Nat induction goal operations")


# The readable type keeps source binder names; its structural companion erases
# only binder display names and metadata. Bound-variable occurrences remain.
alpha_x=extract("theorem alpha_type_x : ∀ x : Nat, x = x := by\n  intro x\n  rfl\n")
alpha_y=extract("theorem alpha_type_y : ∀ y : Nat, y = y := by\n  intro y\n  rfl\n")
other_shape=extract("theorem different_type_shape : ∀ x : Nat, True := by\n  intro x\n  trivial\n")
bound_occurrence=extract("theorem bound_occurrence : ∀ y x : Nat, (x = x) → (x = x) := by\n  intro y\n  intro x\n  intro h\n  exact h\n")
outer_occurrence=extract("theorem outer_occurrence : ∀ y x : Nat, (x = y) → (x = y) := by\n  intro y\n  intro x\n  intro h\n  exact h\n")
assert alpha_x["tree"]["type"]!=alpha_y["tree"]["type"],(alpha_x,alpha_y)
assert alpha_x["tree"]["typeShape"]==alpha_y["tree"]["typeShape"],(alpha_x,alpha_y)
assert alpha_x["tree"]["typeShape"]!=other_shape["tree"]["typeShape"],(alpha_x,other_shape)
assert bound_occurrence["tree"]["typeShape"]!=outer_occurrence["tree"]["typeShape"],(bound_occurrence,outer_occurrence)
print("Lean type shapes distinguish formula structure while ignoring binder display names")


from semantic import patch
source2 = """theorem patch_example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) (hq : Q) : P → R := by
  intro hp
  exact hqr (hpq hp)
"""
tree=extract(source2)["tree"]
target=next(n for n in walk(tree) if n["kind"]=="apply" and n.get("reference")=="hpq")
assert target["editable"] and target["path"].startswith("root/"), target
r=patch(source2,target["path"],"hq")
assert r["statementDefEq"] and r["proofShapePreserved"] and r["status"]=="checked",r
assert any(d["name"]=="hq" and d["type"]=="Q" and d["matchesGoal"] for d in target["scope"]), target
assert not any(d["name"]=="hp" and d["matchesGoal"] for d in target["scope"]), target
assert any(a["function"]=="hpq" and a["argument"]=="hp" for a in target["applications"]),target
noop=patch(source2,target["path"],"hpq hp")
assert noop["unchanged"] and noop["source"]==source2,noop
assert "hqr hq" in r["source"],r
for invalid in ["hp", "unknownVariable", "by sorry"]:
    try:
        patch(source2,target["path"],invalid)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid replacement accepted: "+invalid)
print("Typed replacement, standalone recompilation, statement comparison and rejection passed")

same_type = """theorem same_type (P : Prop) (h1 h2 : P) : P := by
  exact h1
"""
target=next(n for n in walk(extract(same_type)["tree"]) if n["kind"]=="hypothesis" and n["term"]=="h1")
r=patch(same_type,target["path"],"h2")
assert r["proofShapePreserved"] and not r["unchanged"],r
assert "h2" in r["source"],r
print("Same-proposition assumptions retain their distinct proof occurrences; no-op preserves source")

source3 = """theorem witness_example : ∃ n : Nat, True := by
  exact ⟨0, True.intro⟩
"""
w=next(n for n in walk(extract(source3)["tree"]) if n["kind"]=="witness")
assert w["type"]=="Nat" and w["editable"],w
r=patch(source3,w["path"],"1")
assert r["proofShapePreserved"] and not r["unchanged"],r

dependent = """theorem dependent_witness : ∃ n : Nat, n = 0 := by
  exact ⟨0, rfl⟩
"""
w=next(n for n in walk(extract(dependent)["tree"]) if n["kind"]=="witness")
try:
    patch(dependent,w["path"],"1")
except ValueError:
    pass
else:
    raise AssertionError("Invalid dependent witness accepted")

quantified = """theorem quantified (P : Nat → Prop) (h : ∀ n : Nat, P n) (a : Nat) : P a := by
  exact h a
"""
q=next(n for n in walk(extract(quantified)["tree"]) if n.get("reference")=="h" and n["kind"]=="apply")
assert any(a["function"]=="h" and a["argument"]=="a" for a in q["applications"]),q
print("Dependent applications and existential witness replacement/rejection passed")

pair_source = """theorem witness_pair : ∃ n : Nat, n = n := by
  exact ⟨0, rfl⟩
"""
pair_node=next(n for n in walk(extract(pair_source)["tree"]) if n.get("reference")=="Exists.intro")
single=next(n for n in pair_node["children"] if n["kind"]=="witness")
try:
    patch(pair_source,single["path"],"1")
except ValueError:
    pass
else:
    raise AssertionError("Stale equality evidence accepted after witness change")
r=patch(pair_source,pair_node["path"],"Exists.intro (1 : Nat) rfl")
assert r["proofShapePreserved"] and r["statementDefEq"] and not r["unchanged"],r
print("Atomic dependent witness/evidence replacement passed")


# Direct syntactic occurrences distinguish hypotheses even when their types coincide.
dep_source = """theorem dependency_example (P : Prop) (h1 h2 : P) : P := by
  exact h1
"""
dep_node=next(n for n in walk(extract(dep_source)["tree"]) if n["kind"]=="hypothesis" and n["term"]=="h1")
scope={d["name"]:d for d in dep_node["scope"]}
assert scope["h1"]["usedInTerm"] and not scope["h2"]["usedInTerm"],scope
assert scope["P"]["usedInType"] and not scope["h1"]["usedInType"],scope
print("Direct expression dependencies preserve distinct local hypotheses")


# A dependent object or function can require an earlier variable without
# mentioning it directly in the selected application or its result type.
closure_source = """theorem context_closure (n : Nat) (f : Fin (n+1) → True) (x : Fin (n+1)) : True := by
  exact f x
"""
closure_node=next(n for n in walk(extract(closure_source)["tree"]) if n.get("reference")=="f")
ctx={d["name"]:d for d in closure_node["scope"]}
assert ctx["f"]["usedInTerm"] and ctx["x"]["usedInTerm"],ctx
assert not ctx["n"]["usedInTerm"] and not ctx["n"]["usedInType"],ctx
assert ctx["n"]["neededForContext"],ctx
assert ctx["n"]["contextIndex"] in ctx["f"]["dependsOn"],ctx
assert ctx["n"]["contextIndex"] in ctx["x"]["dependsOn"],ctx
assert ctx["n"]["contextIndex"] in ctx["f"]["dependsOnType"],ctx
assert ctx["n"]["contextIndex"] in ctx["x"]["dependsOnType"],ctx
assert not ctx["f"]["dependsOnValue"] and not ctx["x"]["dependsOnValue"],ctx
print("Dependent context closure retained the type of a referenced local object")

# A local let's value can create a context dependency even when its type does not.
let_source = """theorem local_definition_dependency (n : Nat) : ∃ k : Nat, k = n + 1 := by
  let m := n + 1
  exact ⟨m, rfl⟩
"""
let_tree=extract(let_source)["tree"]
let_node=next(n for n in walk(let_tree) if n["kind"]=="let" and n.get("binder")=="m")
let_scope={d["name"]:d for d in let_node["children"][1]["scope"]}
# The elaborated proof term may mention n through the type of rfl.
assert let_scope["m"]["usedInTerm"],let_scope
assert let_scope["n"]["neededForContext"],let_scope
assert let_scope["n"]["contextIndex"] in let_scope["m"]["dependsOnValue"],let_scope
assert let_scope["n"]["contextIndex"] not in let_scope["m"]["dependsOnType"],let_scope
print("Local let closure distinguishes type dependencies from value dependencies")


# The reading profile projects the same actual proof; it deliberately
# skips the eager alternative-application search.
fast=extract(quantified,reading_only=True)
assert fast["profile"]=="reading",fast
full=extract(quantified)
def without_alternatives(t):
    return {k: ([without_alternatives(c) for c in v] if k=="children" else v)
            for k,v in t.items() if k!="applications"}
assert without_alternatives(fast["tree"])==without_alternatives(full["tree"])
assert all(not n.get("applications") for n in walk(fast["tree"]))
print("Reading profile preserves occurrence tree and skips eager search")


# The trace adapter reads Lean's actual TacticInfo nodes. Goal transitions and
# source ranges are taken from the elaborator, never reconstructed from indentation.
from semantic import trace
trace_source = """import Lean

theorem trace_pair (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  -- λ: source bytes must map through the imported prelude.
  constructor
  · exact hp
  · exact hq
"""
trace_result = trace(trace_source)
assert trace_result["schema"] == 1 and trace_result["declaration"] == "trace_pair", trace_result

def walk_trace(nodes):
    for node in nodes:
        yield node
        yield from walk_trace(node.get("children", []))

trace_nodes = list(walk_trace(trace_result["tactics"]))
assert trace_nodes, trace_result
for node in trace_nodes:
    span = node["sourceRange"]
    assert 0 <= span["startByte"] < span["endByte"] <= len(trace_source.encode("utf-8")), node
    assert 1 <= span["start"]["line"] <= span["end"]["line"], node
constructor = next(node for node in trace_nodes if node["syntax"].strip().startswith("constructor"))
assert len(constructor["goalsBefore"]) == 1, constructor
# This InfoTree node covers the full constructor block, including both nested
# bullets; its post-state is therefore the completed parent goal.
assert constructor["goalsAfter"] == [], constructor
assert "∧" in constructor["goalsBefore"][0]["target"], constructor
assert {d["name"] for d in constructor["goalsBefore"][0]["localContext"]} >= {"hp", "hq"}, constructor
exact_hp = next(node for node in trace_nodes if node["syntax"].strip() == "exact hp")
assert len(exact_hp["goalsBefore"]) == 1 and exact_hp["goalsAfter"] == [], exact_hp
assert exact_hp["goalsBefore"][0]["target"] == "P", exact_hp
assert exact_hp["referencedLocals"] == [{"name": "hp", "contextIndex": 3}], exact_hp
assert exact_hp["assignedProofTermCount"] == 1 and exact_hp["assignedProofTermsClosed"], exact_hp
assert trace_result["infoTreeEnabled"] is True and trace_result["infoTreeCount"] > 0, trace_result
assert trace_result["tacticObservationCount"] == len(trace_nodes), (trace_result["tacticObservationCount"], len(trace_nodes))
assert trace_result["tacticInfoCount"] > trace_result["tacticObservationCount"], trace_result
assert exact_hp["infoNodeCount"] == 3, exact_hp
assert exact_hp["termInfoCount"] == 2 and exact_hp["opaque"] is False, exact_hp
assert exact_hp["opaqueRange"] is None and exact_hp["opaqueMapping"] is None, exact_hp
assert exact_hp["sourceRange"]["start"]["line"] == 6, exact_hp
mapped_source = trace_source.encode("utf-8")[exact_hp["sourceRange"]["startByte"]:exact_hp["sourceRange"]["endByte"]].decode("utf-8")
assert mapped_source.strip() == "exact hp", (mapped_source, exact_hp)
exact_hq = next(node for node in trace_nodes if node["syntax"].strip() == "exact hq")
assert exact_hq["goalsBefore"][0]["target"] == "Q", exact_hq
assert "hq" in {d["name"] for d in exact_hq["referencedLocals"]}, exact_hq
assert trace(trace_source) == trace_result, "Same source must produce a deterministic trace."

opaque_source = """theorem opaque_trace (P : Prop) (h : P) : P := by
  assumption
"""
opaque_result = trace(opaque_source)
opaque_tactic = next(node for node in walk_trace(opaque_result["tactics"]) if node["syntax"].strip() == "assumption")
assert opaque_tactic["opaque"] is True, opaque_tactic
assert opaque_tactic["opaqueRange"] == opaque_tactic["sourceRange"], opaque_tactic
assert opaque_tactic["assignedProofTermsClosed"] and "h" in {d["name"] for d in opaque_tactic["referencedLocals"]}, opaque_tactic
print("TRACE_SCHEMA_SAMPLE=" + json.dumps(trace_result, ensure_ascii=False, sort_keys=True))
print("Pinned Lean InfoTree trace captured imported-source byte ranges, nested goals, local context, deterministic output and opaque mappings")
