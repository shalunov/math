import LinearLists1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.local_at
#print axioms IU1796.History.local_at
#check IU1796.History.LocalNorm.basis
#print axioms IU1796.History.LocalNorm.basis
#check IU1796.History.LocalNorm.refine
#print axioms IU1796.History.LocalNorm.refine
#check IU1796.History.LocalNorm.opens
#print axioms IU1796.History.LocalNorm.opens
#check IU1796.History.norm_unique
#print axioms IU1796.History.norm_unique
#check IU1796.History.norm_additive
#print axioms IU1796.History.norm_additive
#check IU1796.History.LinearCopy.subspace
#print axioms IU1796.History.LinearCopy.subspace
#check IU1796.History.linear_subspace_iff
#print axioms IU1796.History.linear_subspace_iff
#check IU1796.History.dAdditive
#print axioms IU1796.History.dAdditive
#check IU1796.History.in_ball
#print axioms IU1796.History.in_ball
#check IU1796.History.norm_opens
#print axioms IU1796.History.norm_opens
#check IU1796.History.additive_code
#print axioms IU1796.History.additive_code
#check IU1796.History.BanachList.linear
#print axioms IU1796.History.BanachList.linear
#check IU1796.History.LinearList.host
#print axioms IU1796.History.LinearList.host
#check IU1796.History.additive_hosts
#print axioms IU1796.History.additive_hosts

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`NormOpens1796, `LocalNormBasis1796, `LinearSubspace1796, `AdditiveCode1796, `LinearLists1796]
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
