import CompleteLengths1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.eventually_max
#print axioms IU1796.History.eventually_max
#check IU1796.History.omega_bound
#print axioms IU1796.History.omega_bound
#check IU1796.History.free_omega
#print axioms IU1796.History.free_omega
#check IU1796.History.fit
#print axioms IU1796.History.fit
#check IU1796.History.simultaneous_prefix
#print axioms IU1796.History.simultaneous_prefix
#check IU1796.History.diagonal
#print axioms IU1796.History.diagonal
#check IU1796.History.enumerate_radii
#print axioms IU1796.History.enumerate_radii
#check IU1796.History.tail_control
#print axioms IU1796.History.tail_control
#check IU1796.History.ball_probes
#print axioms IU1796.History.ball_probes
#check IU1796.History.row_approximation
#print axioms IU1796.History.row_approximation
#check IU1796.History.row_bound
#print axioms IU1796.History.row_bound
#check IU1796.History.SequentialPower.read
#print axioms IU1796.History.SequentialPower.read
#check IU1796.History.SequentialPower.proximity
#print axioms IU1796.History.SequentialPower.proximity
#check IU1796.History.SequentialPower.complete
#print axioms IU1796.History.SequentialPower.complete
#check IU1796.History.paired_rows
#print axioms IU1796.History.paired_rows
#check IU1796.History.full_rows
#print axioms IU1796.History.full_rows
#check IU1796.History.all_bounded
#print axioms IU1796.History.all_bounded
#check IU1796.History.SequentialPower.constants
#print axioms IU1796.History.SequentialPower.constants
#check IU1796.History.SequentialPower.embedding
#print axioms IU1796.History.SequentialPower.embedding
#check IU1796.History.LinearCopy.comp
#print axioms IU1796.History.LinearCopy.comp
#check IU1796.History.complete_lengths
#print axioms IU1796.History.complete_lengths

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`TailFilter1796, `DiagonalTests1796, `CauchyRows1796, `RowApproximation1796, `CompletePower1796, `FullRows1796, `ConstantEmbedding1796, `CompleteLengths1796]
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
