import ContinuationArithmetic1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.record_filter
#print axioms IU1634.Internal.record_filter
#check @IU1634.Internal.record_reappears
#print axioms IU1634.Internal.record_reappears
#check @IU1634.Internal.drop_small
#print axioms IU1634.Internal.drop_small
#check @IU1634.Internal.record_read
#print axioms IU1634.Internal.record_read
#check @IU1634.Internal.continuation_index
#print axioms IU1634.Internal.continuation_index
#check @IU1634.Internal.continuation_continuum
#print axioms IU1634.Internal.continuation_continuum
#check @IU1634.Internal.positive_arithmetic
#print axioms IU1634.Internal.positive_arithmetic
open Lean
run_cmd do
  let localModules := [`RecordFilter1634, `DropBase1634, `RecordRead1634, `ContinuationArithmetic1634]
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
