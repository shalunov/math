import SmallTails1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.graph_projection
#print axioms IU1634.Internal.graph_projection
#check @IU1634.Internal.base_separation
#print axioms IU1634.Internal.base_separation
#check @IU1634.Internal.locked_many
#print axioms IU1634.Internal.locked_many
#check @IU1634.Internal.final_many
#print axioms IU1634.Internal.final_many
#check @IU1634.Internal.continuation_power
#print axioms IU1634.Internal.continuation_power
#check @IU1634.Internal.comparison_power
#print axioms IU1634.Internal.comparison_power
#check @IU1634.Internal.tail_chains
#print axioms IU1634.Internal.tail_chains
open Lean
run_cmd do
  let localModules := [`GraphRestriction1634, `BaseWords1634, `BaseTrace1634, `BasePower1634, `GraphPower1634, `SmallTails1634]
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
