import InverseControl1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.triple
#print axioms IU1796.History.triple
#check IU1796.History.Witness.test
#print axioms IU1796.History.Witness.test
#check IU1796.History.Counted.combine
#print axioms IU1796.History.Counted.combine
#check IU1796.History.controls_counted
#print axioms IU1796.History.controls_counted
#check IU1796.History.group_witness
#print axioms IU1796.History.group_witness
#check IU1796.History.GroupWitness.row
#print axioms IU1796.History.GroupWitness.row
#check IU1796.History.GroupWitness.modulus
#print axioms IU1796.History.GroupWitness.modulus
#check IU1796.History.join_one
#print axioms IU1796.History.join_one
#check IU1796.History.GroupWitness.inv_test
#print axioms IU1796.History.GroupWitness.inv_test
#check IU1796.History.GroupWitness.both_moduli
#print axioms IU1796.History.GroupWitness.both_moduli

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`TripleTruth1796, `ControlAtoms1796, `GroupTruth1796, `InverseControl1796]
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
