import BookSupport1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.slot_escape
#print axioms IU1634.Internal.slot_escape
#check @IU1634.Internal.StepBound.bound_set
#print axioms IU1634.Internal.StepBound.bound_set
#check @IU1634.Internal.book_exists
#print axioms IU1634.Internal.book_exists
#check @IU1634.Internal.field_bag
#print axioms IU1634.Internal.field_bag
#check @IU1634.Internal.Book.bounded
#print axioms IU1634.Internal.Book.bounded
open Lean
run_cmd do
  let localModules := [`BookSlots1634, `RawBooking1634, `BookSupport1634]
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
