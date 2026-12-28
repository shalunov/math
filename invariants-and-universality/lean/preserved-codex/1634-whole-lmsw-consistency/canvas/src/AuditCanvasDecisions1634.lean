import CanvasCount1634
import CanvasWalk1634
import CanvasLimit1634
import CanvasDecisions1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Canvas.simultaneous
#print axioms IU1634.Native.Canvas.simultaneous
#check @IU1634.Native.Canvas.walk
#print axioms IU1634.Native.Canvas.walk
#check @IU1634.Native.Canvas.System.limit
#print axioms IU1634.Native.Canvas.System.limit
#check @IU1634.Native.Canvas.System.decide_all
#print axioms IU1634.Native.Canvas.System.decide_all
open Lean
run_cmd do
  let localModules := [`CanvasCount1634, `CanvasWalk1634, `CanvasLimit1634, `CanvasDecisions1634]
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

