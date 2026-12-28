import ChangedSlices1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.toggle_exists
#print axioms IU1634.Internal.toggle_exists
#check @IU1634.Internal.changed_generic
#print axioms IU1634.Internal.changed_generic
#check @IU1634.Internal.stable_real
#print axioms IU1634.Internal.stable_real
#check @IU1634.Internal.slice_small
#print axioms IU1634.Internal.slice_small
#check @IU1634.Internal.sensitivity
#print axioms IU1634.Internal.sensitivity
open Lean
run_cmd do
  let localModules := [`ToggleBit1634, `ToggleProduct1634, `ToggleSupport1634, `StableReal1634, `ChangedSlices1634]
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
