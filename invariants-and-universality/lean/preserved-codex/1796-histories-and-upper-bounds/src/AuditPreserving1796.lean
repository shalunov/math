import InternalClarkson1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.preserving_power
#print axioms IU1796.History.preserving_power
#check IU1796.History.law_compression
#print axioms IU1796.History.law_compression
#check IU1796.History.law_completion
#print axioms IU1796.History.law_completion
#check IU1796.History.complete_host
#print axioms IU1796.History.complete_host
#check IU1796.History.internal_clarkson
#print axioms IU1796.History.internal_clarkson

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`PreservingPower1796, `PreservingCompletion1796, `InternalClarkson1796]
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
