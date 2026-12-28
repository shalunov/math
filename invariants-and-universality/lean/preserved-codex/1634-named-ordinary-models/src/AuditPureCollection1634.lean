import PureCollection1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.defin_finite
#print axioms IU1634.Internal.defin_finite
#check @IU1634.Internal.defin_pure
#print axioms IU1634.Internal.defin_pure
#check @IU1634.Internal.model_collection_ground
#print axioms IU1634.Internal.model_collection_ground
#check @IU1634.Internal.TransitiveZFC.ordinary
#print axioms IU1634.Internal.TransitiveZFC.ordinary
#check @IU1634.Internal.ordinary_zfc
#print axioms IU1634.Internal.ordinary_zfc
open Lean
run_cmd do
  let localModules := [`GroundMacros1634, `FiniteContexts1634, `PureCollection1634]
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
