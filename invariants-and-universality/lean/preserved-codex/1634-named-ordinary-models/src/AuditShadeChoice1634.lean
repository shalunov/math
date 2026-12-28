import ShadeChoice1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.Graph.star
#print axioms IU1634.Internal.Graph.star
#check @IU1634.Internal.GView.plant
#print axioms IU1634.Internal.GView.plant
#check @IU1634.Internal.can_link_iff
#print axioms IU1634.Internal.can_link_iff
#check @IU1634.Internal.solo_choice
#print axioms IU1634.Internal.solo_choice
#check @IU1634.Internal.choose_shading
#print axioms IU1634.Internal.choose_shading
open Lean
run_cmd do
  let localModules := [`GraphStar1634, `PlantRule1634, `PlantColumn1634, `PositiveShade1634, `ShadeChoice1634]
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
