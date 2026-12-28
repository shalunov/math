import PaletteDecoder1634
import PaletteBits1634
import PaletteBounds1634
import PaletteTwo1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Palette.palette_one
#print axioms IU1634.Native.Palette.palette_one
#check @IU1634.Native.Palette.roof
#print axioms IU1634.Native.Palette.roof
#check @IU1634.Native.Palette.palette_two
#print axioms IU1634.Native.Palette.palette_two
open Lean
run_cmd do
  let localModules := [`PaletteDecoder1634, `PaletteBits1634, `PaletteBounds1634, `PaletteTwo1634]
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

