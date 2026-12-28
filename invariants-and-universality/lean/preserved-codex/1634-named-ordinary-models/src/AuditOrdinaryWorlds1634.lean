import OrdinaryWorlds1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.transpose_model
#print axioms IU1634.Internal.transpose_model
#check @IU1634.Internal.plain_iteration
#print axioms IU1634.Internal.plain_iteration
#check @IU1634.Internal.ordinary_world
#print axioms IU1634.Internal.ordinary_world
#check @IU1634.Internal.first_models
#print axioms IU1634.Internal.first_models
#check @IU1634.Internal.comparison_models
#print axioms IU1634.Internal.comparison_models
open Lean
run_cmd do
  let localModules := [`PlainIteration1634, `OrdinaryWorlds1634]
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
