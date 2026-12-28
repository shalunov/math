import ResolvedCut1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.GView.targets
#print axioms IU1634.Internal.GView.targets
#check @IU1634.Internal.EarlySign.crop
#print axioms IU1634.Internal.EarlySign.crop
#check @IU1634.Internal.GView.vertical
#print axioms IU1634.Internal.GView.vertical
#check @IU1634.Internal.GView.crop_above
#print axioms IU1634.Internal.GView.crop_above
#check @IU1634.Internal.resolved_cut
#print axioms IU1634.Internal.resolved_cut
open Lean
run_cmd do
  let localModules := [`TargetCut1634, `EarlyCut1634, `VerticalCut1634, `ResolvedCut1634]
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
