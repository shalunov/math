import CanvasArithmetic1634
import CanvasRosterRead1634
import CanvasEarly1634
import CanvasInterpret1634
import CanvasUniversal1634
import CanvasBase1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Canvas.System.arithmetic
#print axioms IU1634.Native.Canvas.System.arithmetic
#check @IU1634.Native.Canvas.System.page
#print axioms IU1634.Native.Canvas.System.page
#check @IU1634.Native.Canvas.System.Page.compare
#print axioms IU1634.Native.Canvas.System.Page.compare
#check @IU1634.Native.Canvas.System.universal
#print axioms IU1634.Native.Canvas.System.universal
#check @IU1634.Native.Canvas.System.named_base
#print axioms IU1634.Native.Canvas.System.named_base
#check @IU1634.Native.Canvas.System.ordinary_base
#print axioms IU1634.Native.Canvas.System.ordinary_base
open Lean
run_cmd do
  let localModules := [`CanvasArithmetic1634, `CanvasRosterRead1634, `CanvasEarly1634, `CanvasInterpret1634, `CanvasUniversal1634, `CanvasBase1634]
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

