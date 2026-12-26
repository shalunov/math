import IU222InternalLaw
open Lean IU823FO IU222FO
set_option autoImplicit false
#check @full_product
#check @simultaneous_of_ad
#check @null_union_of_ad
#print axioms IU222FO.full_product
#print axioms IU222FO.simultaneous_of_ad
#print axioms IU222FO.null_union_of_ad
#check @support_of_inputs
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdxFor? `IU222FO.full_product | throwError "missing"
  let m := env.header.moduleNames[i.toNat]!
  unless m == `IU222InternalLaw do throwError "origin"
  let cs := env.header.moduleData[i.toNat]!.constants
  for c in cs do
    for ax in ← collectAxioms c.name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do throwError "axiom {ax}"
  IO.println s!"{m} {cs.size} declarations standard only"
