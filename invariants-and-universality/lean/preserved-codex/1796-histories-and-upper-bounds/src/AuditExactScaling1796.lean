import ExactScaling1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.finite_nat
#print axioms IU1796.History.finite_nat
#check IU1796.History.nonempty_of_ne
#print axioms IU1796.History.nonempty_of_ne
#check IU1796.History.into_product
#print axioms IU1796.History.into_product
#check IU1796.History.into_right
#print axioms IU1796.History.into_right
#check IU1796.History.split_last
#print axioms IU1796.History.split_last
#check IU1796.History.grid_ratio
#print axioms IU1796.History.grid_ratio
#check IU1796.History.frac_num_ge
#print axioms IU1796.History.frac_num_ge
#check IU1796.History.frac_den_ge
#print axioms IU1796.History.frac_den_ge
#check IU1796.History.le_numerator
#print axioms IU1796.History.le_numerator
#check IU1796.History.grid_crossing
#print axioms IU1796.History.grid_crossing
#check IU1796.History.Times.monotone
#print axioms IU1796.History.Times.monotone
#check IU1796.History.Times.swap
#print axioms IU1796.History.Times.swap
#check IU1796.History.Times.increasing
#print axioms IU1796.History.Times.increasing
#check IU1796.History.Times.divide
#print axioms IU1796.History.Times.divide
#check IU1796.History.expand_axis
#print axioms IU1796.History.expand_axis
#check IU1796.History.uniform_product
#print axioms IU1796.History.uniform_product
#check IU1796.History.scalar_window
#print axioms IU1796.History.scalar_window
#check IU1796.History.limit_scale
#print axioms IU1796.History.limit_scale
#check IU1796.History.PushAction.scale
#print axioms IU1796.History.PushAction.scale

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`GridCardinals1796, `GridCrossing1796, `FractionDivision1796, `UniformProduct1796, `ExactScaling1796]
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
