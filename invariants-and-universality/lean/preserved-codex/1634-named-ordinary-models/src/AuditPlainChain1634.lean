import PlainChain1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.Wide.bound
#print axioms IU1634.Internal.Wide.bound
#check @IU1634.Internal.block_merge
#print axioms IU1634.Internal.block_merge
#check @IU1634.Internal.block_widths
#print axioms IU1634.Internal.block_widths
#check @IU1634.Internal.locked_chain
#print axioms IU1634.Internal.locked_chain
#check @IU1634.Internal.plain_chain
#print axioms IU1634.Internal.plain_chain
#check @IU1634.Internal.plain_third
#print axioms IU1634.Internal.plain_third
open Lean
run_cmd do
  let localModules := [`RegularStages1634, `WideSeparation1634, `PayloadMerge1634, `MatchedBlocks1634, `BlockCells1634, `BlockWidths1634, `BlockConflict1634, `PlainChain1634]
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
