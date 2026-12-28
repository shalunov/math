import NativeBareLayer1634
import NativeSprout1634
import NativeStamp1634
import NativeBand1634
import NativeGarden1634
import NativeRowsPower1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Lock.block_scale
#print axioms IU1634.Native.Lock.block_scale
#check @IU1634.Native.Lock.intersection
#print axioms IU1634.Native.Lock.intersection
#check @IU1634.Native.Lock.quot_rows
#print axioms IU1634.Native.Lock.quot_rows
#check @IU1634.Native.Lock.rows_lower
#print axioms IU1634.Native.Lock.rows_lower
#check @IU1634.Native.Lock.prepare
#print axioms IU1634.Native.Lock.prepare
open Lean
run_cmd do
  let localModules := [`NativeBareLayer1634, `NativeSprout1634, `NativeStamp1634, `NativeBand1634, `NativeGarden1634, `NativeRowsPower1634]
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

