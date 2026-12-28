import TailPreserve1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.row_selector
#print axioms IU1634.Internal.row_selector
#check @IU1634.Internal.active_index
#print axioms IU1634.Internal.active_index
#check @IU1634.Internal.active_range
#print axioms IU1634.Internal.active_range
#check @IU1634.Internal.lift_preserved
#print axioms IU1634.Internal.lift_preserved
#check @IU1634.Internal.IsPair.rows
#print axioms IU1634.Internal.IsPair.rows
#check @IU1634.Internal.IsProduct.rows
#print axioms IU1634.Internal.IsProduct.rows
#check @IU1634.Internal.ClosedIn.first
#print axioms IU1634.Internal.ClosedIn.first
#check @IU1634.Internal.continuation_first
#print axioms IU1634.Internal.continuation_first
#check @IU1634.Internal.continuation_second
#print axioms IU1634.Internal.continuation_second
#check @IU1634.Internal.comparison_second
#print axioms IU1634.Internal.comparison_second
#check @IU1634.Internal.cohen_arithmetic
#print axioms IU1634.Internal.cohen_arithmetic
open Lean
run_cmd do
  let localModules := [`RowSelector1634, `ActiveIndex1634, `ActiveRange1634, `RowLift1634, `CohenRows1634, `ClosedFirst1634, `TailPreserve1634]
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
