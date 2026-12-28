import LMSWInternal1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.first_outcome
#print axioms IU1634.Internal.first_outcome
#check @IU1634.Internal.three_endings
#print axioms IU1634.Internal.three_endings
#check @IU1634.Internal.lmsw56_forcing
#print axioms IU1634.Internal.lmsw56_forcing
#check @IU1634.Internal.lmsw56
#print axioms IU1634.Internal.lmsw56
open Lean
run_cmd do
  let localModules := [`FourModels1634, `LMSWInternal1634]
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
