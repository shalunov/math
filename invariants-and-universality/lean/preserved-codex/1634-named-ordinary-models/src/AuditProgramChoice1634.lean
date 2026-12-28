import ProgramChoice1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.grid_bound
#print axioms IU1634.Internal.grid_bound
#check @IU1634.Internal.frame_exists
#print axioms IU1634.Internal.frame_exists
#check @IU1634.Internal.programmed_set
#print axioms IU1634.Internal.programmed_set
#check @IU1634.Internal.programmed_bit
#print axioms IU1634.Internal.programmed_bit
#check @IU1634.Internal.batch_exists
#print axioms IU1634.Internal.batch_exists
open Lean
run_cmd do
  let localModules := [`InternalRanks1634, `CircuitCatalog1634, `GateFrame1634, `GradedProgram1634, `ProgramChoice1634]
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
