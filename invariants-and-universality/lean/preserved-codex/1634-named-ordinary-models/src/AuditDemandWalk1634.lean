import DemandWalk1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.GView.front
#print axioms IU1634.Internal.GView.front
#check @IU1634.Internal.GView.reattach
#print axioms IU1634.Internal.GView.reattach
#check @IU1634.Internal.ReadyAt.demand
#print axioms IU1634.Internal.ReadyAt.demand
#check @IU1634.Internal.answers_in
#print axioms IU1634.Internal.answers_in
#check @IU1634.Internal.answer_iff
#print axioms IU1634.Internal.answer_iff
#check @IU1634.Internal.walk_below
#print axioms IU1634.Internal.walk_below
#check @IU1634.Internal.ClosedIn.fill
#print axioms IU1634.Internal.ClosedIn.fill
open Lean
run_cmd do
  let localModules := [`StageCut1634, `StageLift1634, `PrefixDemand1634, `FrontRelation1634, `DemandWalk1634]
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
