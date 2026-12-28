import StreamPositions1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
#check @IU1634.Internal.GuestRows.stream
#print axioms IU1634.Internal.GuestRows.stream
#check @IU1634.Internal.lift_stream
#print axioms IU1634.Internal.lift_stream
#check @IU1634.Internal.StreamTable.collapse
#print axioms IU1634.Internal.StreamTable.collapse
open Lean
run_cmd do
  let localModules := [`CohenGuestCodes1634, `StreamPositions1634]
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
