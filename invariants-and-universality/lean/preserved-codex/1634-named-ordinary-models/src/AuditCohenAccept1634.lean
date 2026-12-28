import CohenAccept1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.grid_index
#print axioms IU1634.Internal.grid_index
#check @IU1634.Internal.indexed_table
#print axioms IU1634.Internal.indexed_table
#check @IU1634.Internal.transfer_guests
#print axioms IU1634.Internal.transfer_guests
#check @IU1634.Internal.word_map
#print axioms IU1634.Internal.word_map
#check @IU1634.Internal.slices_map
#print axioms IU1634.Internal.slices_map
#check @IU1634.Internal.bundle_map
#print axioms IU1634.Internal.bundle_map
#check @IU1634.Internal.bundle_decoder
#print axioms IU1634.Internal.bundle_decoder
#check @IU1634.Internal.continuous_slice
#print axioms IU1634.Internal.continuous_slice
#check @IU1634.Internal.bundle_fsigma
#print axioms IU1634.Internal.bundle_fsigma
#check @IU1634.Internal.stage_sigma
#print axioms IU1634.Internal.stage_sigma
#check @IU1634.Internal.continuation_test
#print axioms IU1634.Internal.continuation_test
#check @IU1634.Internal.cohen_test
#print axioms IU1634.Internal.cohen_test
open Lean
run_cmd do
  let localModules := [`PackedGrid1634, `ReindexSquare1634, `TransferGuests1634, `SliceWords1634, `BundleMap1634, `BundleTopology1634, `StageAccept1634, `CohenAccept1634]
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
