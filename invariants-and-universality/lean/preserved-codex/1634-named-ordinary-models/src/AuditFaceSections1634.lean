import FaceSections1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.StepBound.charts
#print axioms IU1634.Internal.StepBound.charts
#check @IU1634.Internal.roof_small
#print axioms IU1634.Internal.roof_small
#check @IU1634.Internal.roof_cover
#print axioms IU1634.Internal.roof_cover
#check @IU1634.Internal.face_cover
#print axioms IU1634.Internal.face_cover
open Lean
run_cmd do
  let localModules := [`FaceCharts1634, `TwoFaceBound1634, `FourCover1634, `FaceSections1634]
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
