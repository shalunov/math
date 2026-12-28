import GridWalk1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.PriorGrid.past
#print axioms IU1634.Internal.PriorGrid.past
#check @IU1634.Internal.PriorGrid.fixed
#print axioms IU1634.Internal.PriorGrid.fixed
#check @IU1634.Internal.fixed_shading
#print axioms IU1634.Internal.fixed_shading
#check @IU1634.Internal.step_grid
#print axioms IU1634.Internal.step_grid
#check @IU1634.Internal.grid_walk
#print axioms IU1634.Internal.grid_walk
open Lean
run_cmd do
  let localModules := [`PanelTask1634, `PanelSigns1634, `AdvanceGrid1634, `GridWalk1634]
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
