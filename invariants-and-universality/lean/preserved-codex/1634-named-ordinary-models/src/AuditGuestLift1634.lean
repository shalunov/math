import GuestLift1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.part_func
#print axioms IU1634.Internal.part_func
#check @IU1634.Internal.pair_law
#print axioms IU1634.Internal.pair_law
#check @IU1634.Internal.cohen_law
#print axioms IU1634.Internal.cohen_law
#check @IU1634.Internal.active_list
#print axioms IU1634.Internal.active_list
#check @IU1634.Internal.pad_func
#print axioms IU1634.Internal.pad_func
#check @IU1634.Internal.number_rows
#print axioms IU1634.Internal.number_rows
#check @IU1634.Internal.tail_colors
#print axioms IU1634.Internal.tail_colors
#check @IU1634.Internal.guest_lift
#print axioms IU1634.Internal.guest_lift
open Lean
run_cmd do
  let localModules := [`SpaceTest1634, `TailLaw1634, `ActiveList1634, `NumberRows1634, `TailColors1634, `GuestLift1634]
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
