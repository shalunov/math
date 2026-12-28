import NativeOrderSize1634
import NativeNiceTable1634
import NativeCapture1634
import NativeHostRows1634
import NativeReserve1634
import NativeTwin1634
import NativeErase1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Lock.plain_upper
#print axioms IU1634.Native.Lock.plain_upper
#check @IU1634.Native.Lock.capture
#print axioms IU1634.Native.Lock.capture
#check @IU1634.Native.Lock.host
#print axioms IU1634.Native.Lock.host
#check @IU1634.Native.Lock.reversible
#print axioms IU1634.Native.Lock.reversible
open Lean
run_cmd do
  let localModules := [`NativeOrderSize1634, `NativeNiceTable1634, `NativeCapture1634, `NativeHostRows1634, `NativeReserve1634, `NativeTwin1634, `NativeErase1634]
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

