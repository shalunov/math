import M3CohenTransfer1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
#check @IU1634.Internal.old_tables
#print axioms IU1634.Internal.old_tables
#check @IU1634.Internal.OldTables.transfer_four
#print axioms IU1634.Internal.OldTables.transfer_four
#check @IU1634.Internal.m3_transfer
#print axioms IU1634.Internal.m3_transfer
#check @IU1634.Internal.m3_old_labels
#print axioms IU1634.Internal.m3_old_labels
#check @IU1634.Internal.m3_named_labels
#print axioms IU1634.Internal.m3_named_labels
open Lean
run_cmd do
  let localModules := [`CohenPostprocess1634, `OldFaceLabels1634, `M3CohenTransfer1634]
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
