import QuotientGauge1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.strict_iff
#print axioms IU1796.History.strict_iff
#check IU1796.History.Strict.between
#print axioms IU1796.History.Strict.between
#check IU1796.History.Strict.sum
#print axioms IU1796.History.Strict.sum
#check IU1796.History.smaller_radius
#print axioms IU1796.History.smaller_radius
#check IU1796.History.meet_radius
#print axioms IU1796.History.meet_radius
#check IU1796.History.sum_lower
#print axioms IU1796.History.sum_lower
#check IU1796.History.Rounded.upper
#print axioms IU1796.History.Rounded.upper
#check IU1796.History.Rounded.symm
#print axioms IU1796.History.Rounded.symm
#check IU1796.History.Rounded.change_right
#print axioms IU1796.History.Rounded.change_right
#check IU1796.History.Rounded.change
#print axioms IU1796.History.Rounded.change
#check IU1796.History.Cap.change
#print axioms IU1796.History.Cap.change
#check IU1796.History.Cap.upper
#print axioms IU1796.History.Cap.upper
#check IU1796.History.Cap.round
#print axioms IU1796.History.Cap.round
#check IU1796.History.Cap.triangle
#print axioms IU1796.History.Cap.triangle
#check IU1796.History.Cap.test
#print axioms IU1796.History.Cap.test
#check IU1796.History.Cap.control
#print axioms IU1796.History.Cap.control
#check IU1796.History.Cap.detect
#print axioms IU1796.History.Cap.detect
#check IU1796.History.cap_graph
#print axioms IU1796.History.cap_graph
#check IU1796.History.quotient_core
#print axioms IU1796.History.quotient_core
#check IU1796.History.quotient_gauge
#print axioms IU1796.History.quotient_gauge

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`RadiusArithmetic1796, `RoundLimit1796, `QuotientGauge1796]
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
