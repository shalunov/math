import ValuationMap1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.val_pair
#print axioms IU1634.Internal.val_pair
#check @IU1634.Internal.valuation_names
#print axioms IU1634.Internal.valuation_names
#check @IU1634.Internal.internal_valuation
#print axioms IU1634.Internal.internal_valuation
#check @IU1634.Internal.ordinary_choice
#print axioms IU1634.Internal.ordinary_choice
open Lean
run_cmd do
  let localModules := [`OrderedNames1634, `ValuationMap1634]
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
