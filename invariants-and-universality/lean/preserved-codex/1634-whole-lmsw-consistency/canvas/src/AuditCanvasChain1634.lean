import CanvasArea1634
import CanvasTests1634
import CanvasFit1634
import CanvasCompatible1634
import CanvasChain1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Canvas.System.Fit.compatible
#print axioms IU1634.Native.Canvas.System.Fit.compatible
#check @IU1634.Native.Canvas.System.chain
#print axioms IU1634.Native.Canvas.System.chain
#check @IU1634.Native.Canvas.System.preserve
#print axioms IU1634.Native.Canvas.System.preserve
#check @IU1634.Native.Canvas.System.axioms
#print axioms IU1634.Native.Canvas.System.axioms
#check @IU1634.Native.Canvas.System.third
#print axioms IU1634.Native.Canvas.System.third
open Lean
run_cmd do
  let localModules := [`CanvasArea1634, `CanvasTests1634, `CanvasFit1634, `CanvasCompatible1634, `CanvasChain1634]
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

