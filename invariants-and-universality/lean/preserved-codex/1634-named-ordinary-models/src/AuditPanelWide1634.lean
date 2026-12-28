import PanelWide1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.horizontal_panels
#print axioms IU1634.Internal.horizontal_panels
#check @IU1634.Internal.graph_horizontal
#print axioms IU1634.Internal.graph_horizontal
#check @IU1634.Internal.panel_bound
#print axioms IU1634.Internal.panel_bound
#check @IU1634.Internal.graph_chain
#print axioms IU1634.Internal.graph_chain
open Lean
run_cmd do
  let localModules := [`PullTests1634, `GraphHorizontal1634, `PanelWide1634]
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
