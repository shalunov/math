import FirstPreserved1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.prep_meet
#print axioms IU1634.Internal.prep_meet
#check @IU1634.Internal.clash_bound
#print axioms IU1634.Internal.clash_bound
#check @IU1634.Internal.cohen_width_bound
#print axioms IU1634.Internal.cohen_width_bound
#check @IU1634.Internal.Reading.read
#print axioms IU1634.Internal.Reading.read
#check @IU1634.Internal.finite_refinement
#print axioms IU1634.Internal.finite_refinement
#check @IU1634.Internal.product_cover
#print axioms IU1634.Internal.product_cover
#check @IU1634.Internal.first_no_collapse
#print axioms IU1634.Internal.first_no_collapse
#check @IU1634.Internal.first_successor
#print axioms IU1634.Internal.first_successor
#check @IU1634.Internal.first_arithmetic_remaining
#print axioms IU1634.Internal.first_arithmetic_remaining
open Lean
run_cmd do
  let localModules := [`LocalDensity1634, `PrepMeet1634, `FiniteClash1634, `FiniteWidth1634, `CohenClash1634, `NameMatrix1634, `ProductWidths1634, `FiniteCover1634, `ProductSchedule1634, `OrdinaryCover1634, `FirstPreserved1634]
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
