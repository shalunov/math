import WitnessCollection1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.ordinary_unions
#print axioms IU1634.Internal.ordinary_unions
#check @IU1634.Internal.forced_witnesses
#print axioms IU1634.Internal.forced_witnesses
#check @IU1634.Internal.witness_truth
#print axioms IU1634.Internal.witness_truth
#check @IU1634.Internal.ordinary_collection
#print axioms IU1634.Internal.ordinary_collection
#check @IU1634.Internal.GroundCollection.ordinary
#print axioms IU1634.Internal.GroundCollection.ordinary
open Lean
run_cmd do
  let localModules := [`ValueBounds1634, `WitnessCollection1634]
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
