import UniformPowers1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
#check @IU1634.Internal.NameOfHost.responses
#print axioms IU1634.Internal.NameOfHost.responses
#check @IU1634.Internal.named_size
#print axioms IU1634.Internal.named_size
#check @IU1634.Internal.fixed_arithmetic
#print axioms IU1634.Internal.fixed_arithmetic
open Lean
run_cmd do
  let localModules := [`ResponseNames1634, `UniformPowers1634]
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
