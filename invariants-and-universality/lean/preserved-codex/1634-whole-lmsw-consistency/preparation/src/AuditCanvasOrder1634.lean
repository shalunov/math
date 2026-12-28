import NativeHeight1634
import CanvasRaw1634
import CanvasRoster1634
import CanvasLaw1634
import CanvasOrder1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Canvas.recurse
#print axioms IU1634.Native.Canvas.recurse
#check @IU1634.Native.Canvas.system
#print axioms IU1634.Native.Canvas.system
#check @IU1634.Native.Canvas.System.coded
#print axioms IU1634.Native.Canvas.System.coded
#check @IU1634.Native.Canvas.System.small
#print axioms IU1634.Native.Canvas.System.small
#check @IU1634.Native.Canvas.System.earlier_iff
#print axioms IU1634.Native.Canvas.System.earlier_iff
open Lean
run_cmd do
  let localModules := [`NativeHeight1634, `CanvasRaw1634, `CanvasRoster1634, `CanvasLaw1634, `CanvasOrder1634]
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

