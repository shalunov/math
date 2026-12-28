import PlainSecond1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.chain_schedule
#print axioms IU1634.Internal.chain_schedule
#check @IU1634.Internal.normal_dense
#print axioms IU1634.Internal.normal_dense
#check @IU1634.Internal.top_fusion
#print axioms IU1634.Internal.top_fusion
#check @IU1634.Internal.Reading.total
#print axioms IU1634.Internal.Reading.total
#check @IU1634.Internal.top_decisions
#print axioms IU1634.Internal.top_decisions
#check @IU1634.Internal.thin_values
#print axioms IU1634.Internal.thin_values
#check @IU1634.Internal.plain_second
#print axioms IU1634.Internal.plain_second
open Lean
run_cmd do
  let localModules := [`ChainSchedule1634, `TopExtension1634, `TopFusion1634, `TotalDecisions1634, `PlainSecond1634]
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
