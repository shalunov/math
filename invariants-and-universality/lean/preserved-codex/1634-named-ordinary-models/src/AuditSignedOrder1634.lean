import SignedOrder1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.tick_clock
#print axioms IU1634.Internal.tick_clock
#check @IU1634.Internal.Ground.prefix_recursion
#print axioms IU1634.Internal.Ground.prefix_recursion
#check @IU1634.Internal.prior_eq
#print axioms IU1634.Internal.prior_eq
#check @IU1634.Internal.settle_iff
#print axioms IU1634.Internal.settle_iff
#check @IU1634.Internal.gate_rule_in
#print axioms IU1634.Internal.gate_rule_in
#check @IU1634.Internal.gate_read
#print axioms IU1634.Internal.gate_read
#check @IU1634.Internal.signed_stage
#print axioms IU1634.Internal.signed_stage
#check @IU1634.Internal.SignedStage.down
#print axioms IU1634.Internal.SignedStage.down
#check @IU1634.Internal.SignedStage.build
#print axioms IU1634.Internal.SignedStage.build
#check @IU1634.Internal.SignedStage.at_bank
#print axioms IU1634.Internal.SignedStage.at_bank
open Lean
run_cmd do
  let localModules := [`RowClock1634, `PrefixRecursion1634, `PriorStage1634, `Permission1634, `ScopeRows1634, `AdmissionRule1634, `GateReading1634, `GroundGates1634, `SignedOrder1634]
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
