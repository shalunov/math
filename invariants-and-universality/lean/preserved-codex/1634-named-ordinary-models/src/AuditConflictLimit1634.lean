import ConflictLimit1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.expansion
#print axioms IU1634.Internal.expansion
#check @IU1634.Internal.expansion_bound
#print axioms IU1634.Internal.expansion_bound
#check @IU1634.Internal.all_selected
#print axioms IU1634.Internal.all_selected
#check @IU1634.Internal.Conflicting.bound
#print axioms IU1634.Internal.Conflicting.bound
open Lean
run_cmd do
  let localModules := [`ConflictChoice1634, `ConflictHull1634, `ConflictLimit1634]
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
