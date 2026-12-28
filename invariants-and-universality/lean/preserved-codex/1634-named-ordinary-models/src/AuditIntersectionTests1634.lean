import IntersectionTests1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.Tests.bound
#print axioms IU1634.Internal.Tests.bound
#check @IU1634.Internal.add_tests
#print axioms IU1634.Internal.add_tests
#check @IU1634.Internal.grid_tests
#print axioms IU1634.Internal.grid_tests
#check @IU1634.Internal.pair_tests
#print axioms IU1634.Internal.pair_tests
open Lean
run_cmd do
  let localModules := [`JointTests1634, `FlagTests1634, `PlainRows1634, `ThinGrid1634, `ThinIntersections1634, `IntersectionTests1634]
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
