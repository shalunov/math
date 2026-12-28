import ComparisonSizes1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.tier_size
#print axioms IU1634.Internal.tier_size
#check @IU1634.Internal.locked_size
#print axioms IU1634.Internal.locked_size
#check @IU1634.Internal.plain_size
#print axioms IU1634.Internal.plain_size
#check @IU1634.Internal.stage_size
#print axioms IU1634.Internal.stage_size
#check @IU1634.Internal.comparison_size
#print axioms IU1634.Internal.comparison_size
#check @IU1634.Internal.continuation_size
#print axioms IU1634.Internal.continuation_size
open Lean
run_cmd do
  let localModules := [`TierSize1634, `LockedCardinal1634, `ComparisonSizes1634]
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
