import NativeGreedy1634
import NativeFields1634
import NativeClosure1634
import NativeBoxes1634
import NativeSaturation1634
import NativeThin1634
import NativeProductCover1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.maximal
#print axioms IU1634.Native.maximal
#check @IU1634.Native.add_closed
#print axioms IU1634.Native.add_closed
#check @IU1634.Native.saturate
#print axioms IU1634.Native.saturate
#check @IU1634.Native.family_size
#print axioms IU1634.Native.family_size
#check @IU1634.Native.close_family
#print axioms IU1634.Native.close_family
#check @IU1634.Native.thin_below
#print axioms IU1634.Native.thin_below
#check @IU1634.Native.product_cover
#print axioms IU1634.Native.product_cover
#check @IU1634.Native.product_one
#print axioms IU1634.Native.product_one
#check @IU1634.Native.closed_map
#print axioms IU1634.Native.closed_map
#check @IU1634.Native.first_one
#print axioms IU1634.Native.first_one
open Lean
run_cmd do
  let localModules := [`NativeGreedy1634, `NativeFields1634, `NativeClosure1634, `NativeBoxes1634, `NativeSaturation1634, `NativeThin1634, `NativeProductCover1634]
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

