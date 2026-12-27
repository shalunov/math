import LimitGraph1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.RealOp.closed
#print axioms IU1796.History.RealOp.closed
#check IU1796.History.Exponent.sum_mem
#print axioms IU1796.History.Exponent.sum_mem
#check IU1796.History.Exponent.sum_read
#print axioms IU1796.History.Exponent.sum_read
#check IU1796.History.Exponent.clarkson
#print axioms IU1796.History.Exponent.clarkson
#check IU1796.History.often_iff
#print axioms IU1796.History.often_iff
#check IU1796.History.cut_limit
#print axioms IU1796.History.cut_limit
#check IU1796.History.CutLimit.high
#print axioms IU1796.History.CutLimit.high
#check IU1796.History.CutLimit.low
#print axioms IU1796.History.CutLimit.low
#check IU1796.History.CutLimit.order
#print axioms IU1796.History.CutLimit.order
#check IU1796.History.CutLimit.exact_value
#print axioms IU1796.History.CutLimit.exact_value
#check IU1796.History.Below.combine
#print axioms IU1796.History.Below.combine
#check IU1796.History.sections
#print axioms IU1796.History.sections
#check IU1796.History.Action.mem
#print axioms IU1796.History.Action.mem
#check IU1796.History.length_atoms
#print axioms IU1796.History.length_atoms
#check IU1796.History.length_witness
#print axioms IU1796.History.length_witness
#check IU1796.History.Defines.meet
#print axioms IU1796.History.Defines.meet
#check IU1796.History.LengthWitness.reduct
#print axioms IU1796.History.LengthWitness.reduct
#check IU1796.History.LengthWitness.scalar
#print axioms IU1796.History.LengthWitness.scalar
#check IU1796.History.bound_iff
#print axioms IU1796.History.bound_iff
#check IU1796.History.BoundedRow.add
#print axioms IU1796.History.BoundedRow.add
#check IU1796.History.BoundedRow.scale
#print axioms IU1796.History.BoundedRow.scale
#check IU1796.History.bounded_part
#print axioms IU1796.History.bounded_part
#check IU1796.History.LengthWitness.fixed
#print axioms IU1796.History.LengthWitness.fixed
#check IU1796.History.bounded_carrier
#print axioms IU1796.History.bounded_carrier
#check IU1796.History.limit_code_iff
#print axioms IU1796.History.limit_code_iff
#check IU1796.History.wide_subst
#print axioms IU1796.History.wide_subst
#check IU1796.History.limit_graph
#print axioms IU1796.History.limit_graph
#check IU1796.History.LimitGraph.exact_value
#print axioms IU1796.History.LimitGraph.exact_value

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`ClarksonCuts1796, `CutLimits1796, `SmallSections1796, `LengthLanguage1796, `LengthFrames1796, `FiniteLengths1796, `BoundedCarrier1796, `LimitGraph1796]
  let accept := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  unless env.header.trustLevel == 0 do throwError "Nonzero trust"
  logInfo m!"Trust level {env.header.trustLevel}"
  for (decl, info) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless targets.contains mod do continue
    if info.isUnsafe then throwError "Unsafe {decl}"
    let deps ← collectAxioms decl
    for ax in deps do
      unless accept.contains ax do throwError "Unexpected axiom {ax} for {decl}"
    logInfo m!"Checked {mod} {decl} {deps}"
    found := found.insert mod
    count := count + 1
  for mod in targets do
    unless found.contains mod do throwError "Missing {mod}"
  logInfo m!"Axiom audit passed on {count} new declarations across {targets.size} modules"
