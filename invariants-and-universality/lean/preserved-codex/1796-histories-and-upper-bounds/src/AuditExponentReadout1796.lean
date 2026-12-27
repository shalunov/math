import ExponentReadout1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.complete_compression
#print axioms IU1796.History.complete_compression
#check IU1796.History.LinearCopy.midpoint
#print axioms IU1796.History.LinearCopy.midpoint
#check IU1796.History.above_two_iff
#print axioms IU1796.History.above_two_iff
#check IU1796.History.Exponent.high
#print axioms IU1796.History.Exponent.high
#check IU1796.History.Exponent.high_sum
#print axioms IU1796.History.Exponent.high_sum
#check IU1796.History.Exponent.midpoint
#print axioms IU1796.History.Exponent.midpoint

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`CompleteCompression1796, `ExponentReadout1796]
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
