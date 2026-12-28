import ChainPreserve1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.Chain.values
#print axioms IU1634.Internal.Chain.values
#check @IU1634.Internal.Chain.preserve
#print axioms IU1634.Internal.Chain.preserve
#check @IU1634.Internal.first_chain
#print axioms IU1634.Internal.first_chain
#check @IU1634.Internal.first_higher
#print axioms IU1634.Internal.first_higher
#check @IU1634.Internal.first_arithmetic_complete
#print axioms IU1634.Internal.first_arithmetic_complete
open Lean
run_cmd do
  let localModules := [`ChainValues1634, `ChainPreserve1634]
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
