import GridCCC1634
import NativeGraphCover1634
import NativePreservation1634
import NativeCardinals1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.real_ccc
#print axioms IU1634.Native.real_ccc
#check @IU1634.Native.graph_cover
#print axioms IU1634.Native.graph_cover
#check @IU1634.Native.noncollapse
#print axioms IU1634.Native.noncollapse
#check @IU1634.Native.chain_preserves
#print axioms IU1634.Native.chain_preserves
#check @IU1634.Native.ccc_preserves
#print axioms IU1634.Native.ccc_preserves
#check @IU1634.Native.scale_correct
#print axioms IU1634.Native.scale_correct
#check @IU1634.Native.real_scales
#print axioms IU1634.Native.real_scales
open Lean
run_cmd do
  let localModules := [`GridCCC1634, `NativeGraphCover1634, `NativePreservation1634, `NativeCardinals1634]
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

