import TailOutcome1634
import GlassTopology1634
import GlassLights1634
import GlassPositive1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Tail.Book.outcome
#print axioms IU1634.Native.Tail.Book.outcome
#check @IU1634.Native.Glass.System.sigma
#print axioms IU1634.Native.Glass.System.sigma
#check @IU1634.Native.Glass.System.positive_ending
#print axioms IU1634.Native.Glass.System.positive_ending
#check @IU1634.Native.Glass.System.ending
#print axioms IU1634.Native.Glass.System.ending
#check @IU1634.Native.Glass.System.con_positive
#print axioms IU1634.Native.Glass.System.con_positive
open Lean
run_cmd do
  let localModules := [`TailOutcome1634, `GlassTopology1634, `GlassLights1634, `GlassPositive1634]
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

