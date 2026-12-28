import CanvasPattern1634
import CanvasVotes1634
import CanvasAdvance1634
import CanvasPath1634
import CanvasCombine1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Canvas.Target.advance
#print axioms IU1634.Native.Canvas.Target.advance
#check @IU1634.Native.Canvas.Target.combine
#print axioms IU1634.Native.Canvas.Target.combine
open Lean
run_cmd do
  let localModules := [`CanvasPattern1634, `CanvasVotes1634, `CanvasAdvance1634, `CanvasPath1634, `CanvasCombine1634]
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

