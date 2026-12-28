import SubsetTruth1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.old_functions
#print axioms IU1634.Internal.old_functions
#check @IU1634.Internal.prep_CH
#print axioms IU1634.Internal.prep_CH
#check @IU1634.Internal.Above.subsets
#print axioms IU1634.Internal.Above.subsets
#check @IU1634.Internal.Above.no_collapse
#print axioms IU1634.Internal.Above.no_collapse
#check @IU1634.Internal.second_stage
#print axioms IU1634.Internal.second_stage
open Lean
run_cmd do
  let localModules := [`OldFunctions1634, `OldReals1634, `SubsetTruth1634]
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
