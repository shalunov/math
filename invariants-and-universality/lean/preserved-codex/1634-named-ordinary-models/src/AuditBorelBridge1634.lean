import BorelBridge1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.ProgramFamily.join
#print axioms IU1634.Internal.ProgramFamily.join
#check @IU1634.Internal.cylinder_program
#print axioms IU1634.Internal.cylinder_program
#check @IU1634.Internal.ProgramFamily.algebra
#print axioms IU1634.Internal.ProgramFamily.algebra
#check @IU1634.Internal.borel_bridge
#print axioms IU1634.Internal.borel_bridge
#check @IU1634.Internal.AbstractOutcome.no_borel
#print axioms IU1634.Internal.AbstractOutcome.no_borel
open Lean
run_cmd do
  let localModules := [`GeneratedBorel1634, `BasicPrograms1634, `BorelBridge1634]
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
