import PrepFusion1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.Ground.iterate
#print axioms IU1634.Internal.Ground.iterate
#check @IU1634.Internal.Ground.short
#print axioms IU1634.Internal.Ground.short
#check @IU1634.Internal.Ground.numbers
#print axioms IU1634.Internal.Ground.numbers
#check @IU1634.Internal.Ground.countable_union
#print axioms IU1634.Internal.Ground.countable_union
#check @IU1634.Internal.Ground.prep_domain
#print axioms IU1634.Internal.Ground.prep_domain
#check @IU1634.Internal.prep_fusion
#print axioms IU1634.Internal.prep_fusion
open Lean
run_cmd do
  let localModules := [`GroundRule1634, `GroundCharts1634, `GroundIteration1634, `GroundSelect1634, `GroundGrid1634, `GroundUnion1634, `PrepDomain1634, `PrepFusion1634]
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
