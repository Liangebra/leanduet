import Mathlib.GaussReduced
import Lean
open Lean Elab Command
#print axioms PD.Gauss.I
#print axioms PD.Gauss.Ialpha
#print axioms PD.Gauss.I'
#print axioms PD.Gauss.Gp
#print axioms PD.Gauss.Aux.step
run_cmd do
  let env ← getEnv
  let names := [`PD.Gauss.I, `PD.Gauss.Ialpha, `PD.Gauss.I', `PD.Gauss.Gp]
  for n in names do
    let some ci := env.find? n | throwError "Missing {n}"
    let some v := ci.value? | throwError "No proof {n}"
    logInfo m!"{n}: refs = {v.getUsedConstants.toList}"
  let some orig := (env.find? `PD.Gauss.I).bind ConstantInfo.value? | throwError "Missing I"
  for n in names.tail do
    let some v := (env.find? n).bind ConstantInfo.value? | throwError "Missing proof"
    logInfo m!"I versus {n}, proof alpha equivalence: {orig == v}"
