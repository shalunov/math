import ProgramUnion1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.split_seq
#print axioms IU1634.Internal.split_seq
#check @IU1634.Internal.gate_wires
#print axioms IU1634.Internal.gate_wires
#check @IU1634.Internal.lift_rank
#print axioms IU1634.Internal.lift_rank
#check @IU1634.Internal.GateRows.grade
#print axioms IU1634.Internal.GateRows.grade
#check @IU1634.Internal.GateRows.evaluations
#print axioms IU1634.Internal.GateRows.evaluations
#check @IU1634.Internal.wire_answer
#print axioms IU1634.Internal.wire_answer
#check @IU1634.Internal.inner_gate
#print axioms IU1634.Internal.inner_gate
#check @IU1634.Internal.GateRows.combine
#print axioms IU1634.Internal.GateRows.combine
open Lean
run_cmd do
  let localModules := [`GateColumns1634, `GateWires1634, `WireRank1634, `GradedWires1634, `WireAnswer1634, `ProgramUnion1634]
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
