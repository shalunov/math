import NativeFaceRanks1634
import NativeFaceCover1634
import NativeFaceWidth1634
import NativeFacePacking1634
import NativeFaceLabel1634
import NativeFaceRead1634
import NativeM31634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Face.ranks
#print axioms IU1634.Native.Face.ranks
#check @IU1634.Native.Face.seat_cover
#print axioms IU1634.Native.Face.seat_cover
#check @IU1634.Native.Face.seat_width
#print axioms IU1634.Native.Face.seat_width
#check @IU1634.Native.Face.label
#print axioms IU1634.Native.Face.label
#check @IU1634.Native.Face.four_universal
#print axioms IU1634.Native.Face.four_universal
#check @IU1634.Native.named_m3
#print axioms IU1634.Native.named_m3
#check @IU1634.Native.ordinary_m3
#print axioms IU1634.Native.ordinary_m3
#check @IU1634.Native.con_four
#print axioms IU1634.Native.con_four
open Lean
run_cmd do
  let localModules := [`NativeFaceRanks1634, `NativeFaceCover1634, `NativeFaceWidth1634, `NativeFacePacking1634, `NativeFaceLabel1634, `NativeFaceRead1634, `NativeM31634]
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

