import ProductContinuum1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.StepBound.square
#print axioms IU1634.Internal.StepBound.square
#check @IU1634.Internal.StepBound.subsets
#print axioms IU1634.Internal.StepBound.subsets
#check @IU1634.Internal.real_codes
#print axioms IU1634.Internal.real_codes
#check @IU1634.Internal.first_real_index
#print axioms IU1634.Internal.first_real_index
#check @IU1634.Internal.first_continuum
#print axioms IU1634.Internal.first_continuum
#check @IU1634.Internal.first_higher_remaining
#print axioms IU1634.Internal.first_higher_remaining
open Lean
run_cmd do
  let localModules := [`GroundBounds1634, `SuccessorSquare1634, `SubsetBound1634, `GroundReals1634, `LeastIndex1634, `ProductContinuum1634]
  let env ← getEnv
  for source in localModules do
    let some idx := env.header.moduleNames.idxOf? source
      | throwError "Missing module {source}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {source}"
    for decl in names.qsort Name.lt do
      let used ← collectAxioms decl
      for ax in used do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "Unexpected dependency {ax} in {decl}"
      IO.println s!"verified\t{source}\t{decl}\t{used}"
