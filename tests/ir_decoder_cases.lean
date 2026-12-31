
-- Executed after the adapter is compiled in CI. No external JSON is executed.
namespace LeanDuetDecoderTests
open Lean LeanDuetExtract

def decodeFixture (input : String) : Except String Expr := do
  let j ← Json.parse input
  let (e, _) ← (decodeExpr #[] j).run 12000
  return e

def rejected (input : String) : Bool :=
  match decodeFixture input with
  | .error _ => true
  | .ok _ => false

#guard rejected "[\"bound\",0]"
#guard rejected "[\"local\",0]"
#guard rejected "[\"sort\",[\"unresolved\"]]"
#guard rejected "[\"sort\",[]]"
#guard rejected "[\"nat\",\"01\"]"
#guard rejected "[\"app\",[\"nat\",\"1\"]]"
#guard rejected "[\"const\",[[],\"num\",\"-1\"],[]]"
#guard rejected "[\"pi\",[[],\"str\",\"x\"],\"bad\",[\"sort\",[\"zero\"]],[\"bound\",0]]"
#guard match decodeFixture "[\"nat\",\"9007199254740993\"]" with
  | .ok (.lit (.natVal n)) => n == 9007199254740993
  | _ => false
#guard match decodeFixture "[\"lambda\",[[],\"str\",\"x\"],\"implicit\",[\"sort\",[\"zero\"]],[\"bound\",0]]" with
  | .ok (.lam (.str .anonymous "x") (.sort .zero) (.bvar 0) .implicit) => true
  | _ => false


open Lean Meta Elab Command in
elab "#duet_test_local_let" : command => liftTermElabM do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    withLocalDeclD `unused (mkConst ``Nat) fun _ => do
      withLetDecl `x (mkConst ``Nat) n fun x => do
        let e ← mkAppM ``Eq.refl #[x]
        let goal ← inferType e
        let (j, _) ← (encodeJudgment e goal none).run 12000
        unless (j.getObjVal? "roundTrip").isOk do
          throwError "Missing round trip for local let"
        let (t, _, deps) ← abstractProof e
        unless (deps.map LocalDecl.userName) == #[`n, `x] do
          throwError "Local-let dependency closure is incorrect"
        match t with
        | .lam _ _ (.letE ..) _ => pure ()
        | _ => throwError "A local definition was not retained as a let"
        logInfo "Dependent local-let abstraction and fresh-context check passed"

#duet_test_local_let


-- Same proposition, different proof terms; different proposition as control.
theorem benchmarkA (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
theorem benchmarkB (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  apply And.intro
  · exact hp
  · exact hq
theorem benchmarkC (p q : Prop) (hp : p) (_hq : q) : p := hp

open Lean Meta Elab Command in
elab "#duet_test_statement_comparison" : command => liftTermElabM do
  unless ← compareTheoremStatements `LeanDuetDecoderTests.benchmarkA `LeanDuetDecoderTests.benchmarkB do
    throwError "Same statement rejected"
  if ← compareTheoremStatements `LeanDuetDecoderTests.benchmarkA `LeanDuetDecoderTests.benchmarkC then
    throwError "Different statement accepted"

#duet_test_statement_comparison

end LeanDuetDecoderTests

