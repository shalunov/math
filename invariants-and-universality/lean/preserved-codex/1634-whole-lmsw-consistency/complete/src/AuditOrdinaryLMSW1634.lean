import StripCylinders1634
import StripFilter1634
import StripAlgebra1634
import StripSignal1634
import StripIntermediate1634
import OrdinaryLMSW1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Strip.Grid.cylinders
#print axioms IU1634.Native.Strip.Grid.cylinders
#check @IU1634.Native.Strip.Grid.closed_union
#print axioms IU1634.Native.Strip.Grid.closed_union
#check @IU1634.Native.Strip.Grid.algebra
#print axioms IU1634.Native.Strip.Grid.algebra
#check @IU1634.Native.Strip.Grid.no_borel
#print axioms IU1634.Native.Strip.Grid.no_borel
#check @IU1634.Native.Strip.Grid.intermediate_ending
#print axioms IU1634.Native.Strip.Grid.intermediate_ending
#check @IU1634.Native.Strip.Grid.con_intermediate
#print axioms IU1634.Native.Strip.Grid.con_intermediate
#check @IU1634.Native.m3_product
#print axioms IU1634.Native.m3_product
#check @IU1634.Native.continuations
#print axioms IU1634.Native.continuations
#check @IU1634.Native.named_outcomes
#print axioms IU1634.Native.named_outcomes
#check @IU1634.Native.consistency_of_outcomes
#print axioms IU1634.Native.consistency_of_outcomes
#check @IU1634.Native.con_lmsw56
#print axioms IU1634.Native.con_lmsw56
#check @IU1634.uni_lmsw56
#print axioms IU1634.uni_lmsw56
open Lean
run_cmd do
  let localModules := [`StripCylinders1634, `StripFilter1634, `StripAlgebra1634, `StripSignal1634, `StripIntermediate1634, `OrdinaryLMSW1634]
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

