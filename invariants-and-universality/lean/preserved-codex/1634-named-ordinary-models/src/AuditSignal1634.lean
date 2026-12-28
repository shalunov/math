import Signal1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.space_pick
#print axioms IU1634.Internal.space_pick
#check @IU1634.Internal.column_index
#print axioms IU1634.Internal.column_index
#check @IU1634.Internal.nonsensitive_row
#print axioms IU1634.Internal.nonsensitive_row
#check @IU1634.Internal.flip_inputs
#print axioms IU1634.Internal.flip_inputs
#check @IU1634.Internal.stable_code
#print axioms IU1634.Internal.stable_code
#check @IU1634.Internal.signal_index
#print axioms IU1634.Internal.signal_index
#check @IU1634.Internal.signal_flip
#print axioms IU1634.Internal.signal_flip
open Lean
run_cmd do
  let localModules := [`InternalCovers1634, `ColumnIndex1634, `FreshColumn1634, `StableCode1634, `Signal1634]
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
