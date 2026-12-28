import NativeLayer1634
import NativeLayerCollapse1634
import NativeLayout1634
import NativePairCodes1634
import NativePairMask1634
import NativeGridMask1634
import NativePlainSecond1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Lock.Layer.bound_below
#print axioms IU1634.Native.Lock.Layer.bound_below
#check @IU1634.Native.Lock.Layer.second
#print axioms IU1634.Native.Lock.Layer.second
#check @IU1634.Native.Lock.outer_closed
#print axioms IU1634.Native.Lock.outer_closed
#check @IU1634.Native.Lock.pair_mask
#print axioms IU1634.Native.Lock.pair_mask
#check @IU1634.Native.Lock.inner_merge
#print axioms IU1634.Native.Lock.inner_merge
#check @IU1634.Native.Lock.plain_layer
#print axioms IU1634.Native.Lock.plain_layer
#check @IU1634.Native.Lock.plain_second
#print axioms IU1634.Native.Lock.plain_second
#check @IU1634.Native.Lock.plain_scale
#print axioms IU1634.Native.Lock.plain_scale
#check @IU1634.Native.Lock.plain_continuum
#print axioms IU1634.Native.Lock.plain_continuum
open Lean
run_cmd do
  let localModules := [`NativeLayer1634, `NativeLayerCollapse1634, `NativeLayout1634, `NativePairCodes1634, `NativePairMask1634, `NativeGridMask1634, `NativePlainSecond1634]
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

