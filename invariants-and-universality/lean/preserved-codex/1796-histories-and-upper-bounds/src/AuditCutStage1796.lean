import PositiveCutStage1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.dAccumulates
#print axioms IU1796.History.dAccumulates
#check IU1796.History.scan_transition
#print axioms IU1796.History.scan_transition
#check IU1796.History.accumulation
#print axioms IU1796.History.accumulation
#check IU1796.History.dTotal
#print axioms IU1796.History.dTotal
#check IU1796.History.RealOp.add_bound
#print axioms IU1796.History.RealOp.add_bound
#check IU1796.History.RealOp.add_zero_left
#print axioms IU1796.History.RealOp.add_zero_left
#check IU1796.History.finite_total
#print axioms IU1796.History.finite_total
#check IU1796.History.Accumulates.step
#print axioms IU1796.History.Accumulates.step
#check IU1796.History.Total.zero
#print axioms IU1796.History.Total.zero
#check IU1796.History.Total.single
#print axioms IU1796.History.Total.single
#check IU1796.History.DirectStage.total
#print axioms IU1796.History.DirectStage.total
#check IU1796.History.moment_length
#print axioms IU1796.History.moment_length
#check IU1796.History.MomentLength.axis
#print axioms IU1796.History.MomentLength.axis
#check IU1796.History.all_moment_copies
#print axioms IU1796.History.all_moment_copies
#check IU1796.History.row_retract
#print axioms IU1796.History.row_retract
#check IU1796.History.DirectStage.symmetric_rows
#print axioms IU1796.History.DirectStage.symmetric_rows
#check IU1796.History.consistent_length
#print axioms IU1796.History.consistent_length
#check IU1796.History.MomentLength.finite
#print axioms IU1796.History.MomentLength.finite
#check IU1796.History.MomentLength.entry
#print axioms IU1796.History.MomentLength.entry
#check IU1796.History.finite_reduction
#print axioms IU1796.History.finite_reduction
#check IU1796.History.cut_reduction
#print axioms IU1796.History.cut_reduction
#check IU1796.History.positive_cut_stage
#print axioms IU1796.History.positive_cut_stage

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`PowerScan1796, `FinitePowerTotal1796, `TotalBounds1796, `TotalSingleton1796, `MomentLength1796, `AllMomentCopies1796, `LengthSymmetry1796, `FiniteScalarTests1796, `FiniteScalarReduction1796, `CutHostReduction1796, `PositiveCutStage1796]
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
