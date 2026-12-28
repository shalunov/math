import PanelConflict1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.pick_panels
#print axioms IU1634.Internal.pick_panels
#check @IU1634.Internal.panel_antichain
#print axioms IU1634.Internal.panel_antichain
#check @IU1634.Internal.edge_duo
#print axioms IU1634.Internal.edge_duo
#check @IU1634.Internal.signal_duo
#print axioms IU1634.Internal.signal_duo
#check @IU1634.Internal.panel_separate
#print axioms IU1634.Internal.panel_separate
open Lean
run_cmd do
  let localModules := [`PanelCriterion1634, `PanelFamily1634, `PanelTests1634, `SignalTests1634, `PanelConflict1634]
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
