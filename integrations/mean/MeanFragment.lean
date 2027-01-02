import Lean

/- Port of Mean.Syntax, Mean.Render and Mean.RoundTrip at bcc6b85b59e29c9209ecbd0024e413f6e201571c.
   Copyright (c) 2026 Erik Demaine. MIT, see LICENSE in this directory.
   Isolated command vocabulary: never append this grammar to user projects. -/
namespace LeanDuetMean
open Lean Meta Elab Term

syntax "for" "every" "natural" "number" ident ":" term : term
syntax "for" "all" "natural" "numbers" ident ":" term : term
macro_rules
  | `(for every natural number $x:ident : $body:term) => `(∀ $x : Nat, $body)
  | `(for all natural numbers $x:ident : $body:term) => `(∀ $x : Nat, $body)

def sentenceBody : Lean.Parser.Parser :=
  Lean.Parser.withForbidden "." Lean.Parser.termParser
syntax "Definition" ":" ident "is" sentenceBody "." : command
syntax "Theorem" ident ":" term "Proof" ":" term : command
macro_rules
  | `(command| Definition: $n:ident is $v:term .) => `(command| def $n := $v)
  | `(command| Theorem $n:ident : $p:term Proof: $h:term) =>
    `(command| theorem $n : $p := $h)

private partial def render (e : Expr) : MetaM String := do
  if let .forallE n d b .default := e.consumeMData then
    if d.isConstOf ``Nat && !n.isAnonymous && !n.hasMacroScopes then
      return ← withLocalDeclD n d fun x => do
        let body ← render (b.instantiate1 x)
        return s!"for every natural number {(← ppExpr x).pretty}: {body}"
  return (← ppExpr e).pretty

private partial def checkBinders (a b : Expr) : TermElabM Unit := do
  match a.consumeMData, b.consumeMData with
  | .lam _ t u bi, .lam _ t' u' bi'
  | .forallE _ t u bi, .forallE _ t' u' bi' =>
    unless bi == bi' do throwError "changed binder visibility"
    checkBinders t t'
    checkBinders u u'
  | _, _ => pure ()

-- Check the expression only. This gives no proof-route or declaration
-- metadata guarantee. Definitions must infer their own result type.
elab "#duet_mean " id:ident : command => Command.liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let (e, kind) ← match ci with
    | .defnInfo d => pure (d.value, "definition")
    | .thmInfo t => pure (t.type, "statement")
    | _ => throwError "expected a theorem or definition"
  let text ← render e
  let .ok stx := Parser.runParserCategory (← getEnv) `term text
    | throwError "unparseable Mean fragment"
  let v ← elabTermEnsuringType stx none (implicitLambda := false)
  synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if e.hasSorry || v.hasSorry || e.hasMVar || v.hasMVar then throwError "incomplete expression"
  checkBinders e v
  unless ← isDefEq (← inferType e) (← inferType v) do throwError "type changed"
  unless ← isDefEq e v do throwError "expression changed"
  let typeText := (← ppExpr (← inferType e)).pretty
  let report := Json.mkObj [("name", toJson n.toString), ("kind", toJson kind),
    ("type", toJson typeText), ("text", toJson text), ("status", toJson "expression-defeq")]
  logInfo m!"LEANDUET_JSON:{report.compress}"
end LeanDuetMean
