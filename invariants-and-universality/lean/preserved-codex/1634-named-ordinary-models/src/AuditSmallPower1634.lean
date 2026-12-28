import SmallPower1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.maximal_ground
#print axioms IU1634.Internal.maximal_ground
#check @IU1634.Internal.Entries.antichains
#print axioms IU1634.Internal.Entries.antichains
#check @IU1634.Internal.Entries.nice
#print axioms IU1634.Internal.Entries.nice
#check @IU1634.Internal.Chain.power_bound
#print axioms IU1634.Internal.Chain.power_bound
#check @IU1634.Internal.plain_upper
#print axioms IU1634.Internal.plain_upper
open Lean
run_cmd do
  let localModules := [`GreedyRows1634, `EntryAntichains1634, `SmallPower1634]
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
