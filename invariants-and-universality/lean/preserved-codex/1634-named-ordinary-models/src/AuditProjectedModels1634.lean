import ProjectedModels1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.recovers_exists
#print axioms IU1634.Internal.recovers_exists
#check @IU1634.Internal.recovers_sound
#print axioms IU1634.Internal.recovers_sound
#check @IU1634.Internal.extension_minimal
#print axioms IU1634.Internal.extension_minimal
#check @IU1634.Internal.Above.models
#print axioms IU1634.Internal.Above.models
#check @IU1634.Internal.IsProduct.left_models
#print axioms IU1634.Internal.IsProduct.left_models
#check @IU1634.Internal.IsProduct.right_models
#print axioms IU1634.Internal.IsProduct.right_models
open Lean
run_cmd do
  let localModules := [`ValuationClosure1634, `ProjectedModels1634]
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
