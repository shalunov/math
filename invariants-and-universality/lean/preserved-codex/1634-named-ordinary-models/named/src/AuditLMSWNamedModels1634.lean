import LMSWNamedModels1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
#check @IU1634.Internal.named_endings
#print axioms IU1634.Internal.named_endings
#check @IU1634.Internal.comparison_deltas
#print axioms IU1634.Internal.comparison_deltas
#check @IU1634.Internal.named_worlds
#print axioms IU1634.Internal.named_worlds
#check @IU1634.Internal.uni_lmsw56_named_forcing
#print axioms IU1634.Internal.uni_lmsw56_named_forcing
#check @IU1634.Internal.uni_lmsw56_named_models
#print axioms IU1634.Internal.uni_lmsw56_named_models
#check @IU1634.Internal.uni_lmsw56_named_relative
#print axioms IU1634.Internal.uni_lmsw56_named_relative
open Lean
run_cmd do
  let localModules := [`ThreeNamedEndings1634, `LMSWNamedModels1634]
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
