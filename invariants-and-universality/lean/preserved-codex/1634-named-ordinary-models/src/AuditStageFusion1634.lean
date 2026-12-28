import StageFusion1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.graph_view
#print axioms IU1634.Internal.graph_view
#check @IU1634.Internal.passes_iff
#print axioms IU1634.Internal.passes_iff
#check @IU1634.Internal.graph_limit
#print axioms IU1634.Internal.graph_limit
#check @IU1634.Internal.stage_fusion
#print axioms IU1634.Internal.stage_fusion
#check @IU1634.Internal.stage_closed
#print axioms IU1634.Internal.stage_closed
#check @IU1634.Internal.comparison_first
#print axioms IU1634.Internal.comparison_first
open Lean
run_cmd do
  let localModules := [`GraphView1634, `PrefixSigns1634, `GraphFields1634, `GraphBase1634, `GraphLimit1634, `StageFusion1634]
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
