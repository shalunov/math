import LockedDescent1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.RowFamily.tier
#print axioms IU1634.Internal.RowFamily.tier
#check @IU1634.Internal.RowFamily.locks
#print axioms IU1634.Internal.RowFamily.locks
#check @IU1634.Internal.project_tier
#print axioms IU1634.Internal.project_tier
#check @IU1634.Internal.block_fusion
#print axioms IU1634.Internal.block_fusion
#check @IU1634.Internal.locked_fusion
#print axioms IU1634.Internal.locked_fusion
open Lean
run_cmd do
  let localModules := [`LockedFamily1634, `LockedUnion1634, `TierProjection1634, `BlockFusion1634, `LockedDescent1634]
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
