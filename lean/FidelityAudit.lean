-- Independent evidence from the elaborated theorem, not from model labels.
-- Appended only to trusted code explicitly selected for Lean execution.
namespace LeanDuetFidelity
open Lean Meta Elab Command

/-- A bounded traversal of the original expression without unfolding constants.
    The budget counts visits, not distinct DAG nodes. -/
partial def visitConstants (e : Expr) (fuel : Nat) (refs : Array Name) :
    Nat × Array Name :=
  if fuel == 0 then (0, refs) else
  let left := fuel - 1
  let add := fun n => if refs.contains n then refs else refs.push n
  match e with
  | .const n _ => (left, add n)
  | .proj n _ body => visitConstants body left (add n)
  | .app f a =>
      let (remaining, found) := visitConstants f left refs
      visitConstants a remaining found
  | .lam _ t body _ | .forallE _ t body _ =>
      let (remaining, found) := visitConstants t left refs
      visitConstants body remaining found
  | .letE _ t v body _ =>
      let (remaining, found) := visitConstants t left refs
      let (remaining', found') := visitConstants v remaining found
      visitConstants body remaining' found'
  | .mdata _ body => visitConstants body left refs
  | _ => (left, refs)

def referenceEvidence (e : Expr) : MetaM Json := do
  let (remaining, names) := visitConstants e 100000 #[]
  let env ← getEnv
  let limited := names.extract 0 (min names.size 512)
  let rows := limited.map fun n =>
    let kind := match env.find? n with
      | some (.thmInfo _) => "theorem"
      | some (.axiomInfo _) => "axiom"
      | some (.defnInfo _) => "definition"
      | some (.opaqueInfo _) => "opaque"
      | _ => "other"
    Json.mkObj [("name", toJson n.toString), ("kind", toJson kind)]
  return Json.mkObj [
    ("references", Json.arr rows),
    ("truncated", toJson (remaining == 0 || names.size > 512)),
    ("visitedExpressionNodes", toJson (100000 - remaining)),
    ("observedDistinctConstants", toJson names.size)
  ]

elab "#duet_fidelity_audit " n:ident : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let statement ← ppExpr v.type
    let statementRefs ← referenceEvidence v.type
    let proofRefs ← referenceEvidence v.value
    let result := Json.mkObj [
      ("schema", toJson (1 : Nat)),
      ("declaration", toJson n.getId.toString),
      ("statement", toJson statement.pretty),
      ("universeParameters", toJson (v.levelParams.map Name.toString)),
      ("statementEvidence", statementRefs),
      ("proofEvidence", proofRefs)
    ]
    logInfo m!"LEANDUET_FIDELITY_JSON:{result.compress}"

end LeanDuetFidelity
