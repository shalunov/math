import CountableStage1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.Ground.cumulative
#print axioms IU1634.Internal.Ground.cumulative
#check @IU1634.Internal.Square.union
#print axioms IU1634.Internal.Square.union
#check @IU1634.Internal.StepBound.bounded
#print axioms IU1634.Internal.StepBound.bounded
#check @IU1634.Internal.StepBound.row_bound
#print axioms IU1634.Internal.StepBound.row_bound
open Lean
run_cmd do
  let localModules := [`OrdinalRecursion1634, `HistoryRows1634, `LargerUnion1634, `CountableStage1634]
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
