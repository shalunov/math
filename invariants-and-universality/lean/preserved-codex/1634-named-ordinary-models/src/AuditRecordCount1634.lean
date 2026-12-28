import RecordCount1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.open_count
#print axioms IU1634.Internal.open_count
#check @IU1634.Internal.record_merge
#print axioms IU1634.Internal.record_merge
#check @IU1634.Internal.LocalVis.capture
#print axioms IU1634.Internal.LocalVis.capture
#check @IU1634.Internal.row_width
#print axioms IU1634.Internal.row_width
#check @IU1634.Internal.record_capture
#print axioms IU1634.Internal.record_capture
open Lean
run_cmd do
  let localModules := [`OpenWidth1634, `RecordMerge1634, `VisibleRows1634, `RecordLevels1634, `RecordCount1634]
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
