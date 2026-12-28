import CanvasSettle1634
import CanvasPaint1634
import CanvasInstall1634
import CanvasReach1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Canvas.System.vote
#print axioms IU1634.Native.Canvas.System.vote
#check @IU1634.Native.Canvas.System.install
#print axioms IU1634.Native.Canvas.System.install
#check @IU1634.Native.Canvas.System.reach
#print axioms IU1634.Native.Canvas.System.reach
open Lean
run_cmd do
  let localModules := [`CanvasSettle1634, `CanvasPaint1634, `CanvasInstall1634, `CanvasReach1634]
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

