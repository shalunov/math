import CutPowers1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.powers
#print axioms IU1796.History.powers
#check IU1796.History.RowPowers.row
#print axioms IU1796.History.RowPowers.row
#check IU1796.History.RowPowers.step
#print axioms IU1796.History.RowPowers.step
#check IU1796.History.AtLeastOne.mul
#print axioms IU1796.History.AtLeastOne.mul
#check IU1796.History.Times.bound
#print axioms IU1796.History.Times.bound
#check IU1796.History.RowPowers.positive
#print axioms IU1796.History.RowPowers.positive
#check IU1796.History.RowPowers.lower
#print axioms IU1796.History.RowPowers.lower
#check IU1796.History.joint_bound
#print axioms IU1796.History.joint_bound
#check IU1796.History.dRoot
#print axioms IU1796.History.dRoot
#check IU1796.History.root_iff
#print axioms IU1796.History.root_iff
#check IU1796.History.common_root_bound
#print axioms IU1796.History.common_root_bound
#check IU1796.History.dBracket
#print axioms IU1796.History.dBracket
#check IU1796.History.bracket_iff
#print axioms IU1796.History.bracket_iff
#check IU1796.History.power_cut
#print axioms IU1796.History.power_cut
#check IU1796.History.power_graph
#print axioms IU1796.History.power_graph

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`PowerRows1796, `PowerBounds1796, `RationalPowerTest1796, `CutPowers1796]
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
