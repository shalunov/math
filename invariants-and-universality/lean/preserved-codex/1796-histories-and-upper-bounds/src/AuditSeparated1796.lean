import SeparatedGroup1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.limit_tests
#print axioms IU1796.History.limit_tests
#check IU1796.History.PowerAlgebra.turn
#print axioms IU1796.History.PowerAlgebra.turn
#check IU1796.History.limit_pre
#print axioms IU1796.History.limit_pre
#check IU1796.History.Near.refl
#print axioms IU1796.History.Near.refl
#check IU1796.History.Near.symm
#print axioms IU1796.History.Near.symm
#check IU1796.History.Near.trans
#print axioms IU1796.History.Near.trans
#check IU1796.History.Near.left
#print axioms IU1796.History.Near.left
#check IU1796.History.Near.right
#print axioms IU1796.History.Near.right
#check IU1796.History.Near.mul
#print axioms IU1796.History.Near.mul
#check IU1796.History.Near.inv
#print axioms IU1796.History.Near.inv
#check IU1796.History.near_graph
#print axioms IU1796.History.near_graph
#check IU1796.History.representatives
#print axioms IU1796.History.representatives
#check IU1796.History.Representatives.val
#print axioms IU1796.History.Representatives.val
#check IU1796.History.Representatives.mul
#print axioms IU1796.History.Representatives.mul
#check IU1796.History.Representatives.inv
#print axioms IU1796.History.Representatives.inv
#check IU1796.History.separated_group
#print axioms IU1796.History.separated_group
#check IU1796.History.Separation.turn
#print axioms IU1796.History.Separation.turn
#check IU1796.History.Separation.onto
#print axioms IU1796.History.Separation.onto

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`LimitTests1796, `NearCongruence1796, `Representatives1796, `SeparatedGroup1796]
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
