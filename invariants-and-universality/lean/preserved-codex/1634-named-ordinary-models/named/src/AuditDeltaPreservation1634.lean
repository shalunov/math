import DeltaPreservation1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
#check @IU1634.Internal.AddDelta.ccc
#print axioms IU1634.Internal.AddDelta.ccc
#check @IU1634.Internal.three_preserved
#print axioms IU1634.Internal.three_preserved
#check @IU1634.Internal.named_first
#print axioms IU1634.Internal.named_first
open Lean
run_cmd do
  let localModules := [`DeltaPreservation1634]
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
