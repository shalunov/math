import ClosedBorel1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.CylinderAlgebra.patch
#print axioms IU1634.Internal.CylinderAlgebra.patch
#check @IU1634.Internal.avoid_closed
#print axioms IU1634.Internal.avoid_closed
#check @IU1634.Internal.patch_catalog
#print axioms IU1634.Internal.patch_catalog
#check @IU1634.Internal.closed_borel
#print axioms IU1634.Internal.closed_borel
#check @IU1634.Internal.fsigma_borel
#print axioms IU1634.Internal.fsigma_borel
open Lean
run_cmd do
  let localModules := [`CylinderJoins1634, `BasicNeighborhood1634, `CylinderFamily1634, `ClosedBorel1634]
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
