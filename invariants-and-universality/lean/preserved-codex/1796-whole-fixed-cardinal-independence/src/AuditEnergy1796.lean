import EnergyDefinite1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.lower_two
#print axioms IU1796.Lower.lower_two
#check IU1796.Lower.curve_square
#print axioms IU1796.Lower.curve_square
#check IU1796.Lower.doubled_power
#print axioms IU1796.Lower.doubled_power
#check IU1796.Lower.principal_two
#print axioms IU1796.Lower.principal_two
#check IU1796.Lower.power_gap
#print axioms IU1796.Lower.power_gap
#check IU1796.Lower.quadratic_cost
#print axioms IU1796.Lower.quadratic_cost
#check IU1796.Lower.Vec.get_eq
#print axioms IU1796.Lower.Vec.get_eq
#check IU1796.Lower.finite_le
#print axioms IU1796.Lower.finite_le
#check IU1796.Lower.Vec.support
#print axioms IU1796.Lower.Vec.support
#check IU1796.Lower.Vec.total
#print axioms IU1796.Lower.Vec.total
#check IU1796.Lower.Vec.read
#print axioms IU1796.Lower.Vec.read
#check IU1796.Lower.Vec.sum_eq
#print axioms IU1796.Lower.Vec.sum_eq
#check IU1796.Lower.Vec.sum_zero
#print axioms IU1796.Lower.Vec.sum_zero
#check IU1796.Lower.Vec.delta_sum
#print axioms IU1796.Lower.Vec.delta_sum
#check IU1796.Lower.Vec.unique
#print axioms IU1796.Lower.Vec.unique
#check IU1796.Lower.Vec.finite
#print axioms IU1796.Lower.Vec.finite
#check IU1796.Lower.Vec.build
#print axioms IU1796.Lower.Vec.build
#check IU1796.Lower.Vec.binary
#print axioms IU1796.Lower.Vec.binary
#check IU1796.Lower.Vec.plus
#print axioms IU1796.Lower.Vec.plus
#check IU1796.Lower.Vec.times
#print axioms IU1796.Lower.Vec.times
#check IU1796.Lower.Vec.stretch
#print axioms IU1796.Lower.Vec.stretch
#check IU1796.Lower.Vec.raise
#print axioms IU1796.Lower.Vec.raise
#check IU1796.Lower.Vec.sum_add
#print axioms IU1796.Lower.Vec.sum_add
#check IU1796.Lower.Vec.sum_scale
#print axioms IU1796.Lower.Vec.sum_scale
#check IU1796.Lower.Vec.sum_mono
#print axioms IU1796.Lower.Vec.sum_mono
#check IU1796.Lower.Vec.sum_compare
#print axioms IU1796.Lower.Vec.sum_compare
#check IU1796.Lower.Vec.sum_eq_add
#print axioms IU1796.Lower.Vec.sum_eq_add
#check IU1796.Lower.Vec.quadratic
#print axioms IU1796.Lower.Vec.quadratic
#check IU1796.Lower.score_read
#print axioms IU1796.Lower.score_read
#check IU1796.Lower.moment_read
#print axioms IU1796.Lower.moment_read
#check IU1796.Lower.score_scale
#print axioms IU1796.Lower.score_scale
#check IU1796.Lower.score_cost
#print axioms IU1796.Lower.score_cost
#check IU1796.Lower.moment_scale
#print axioms IU1796.Lower.moment_scale
#check IU1796.Lower.Vec.splice
#print axioms IU1796.Lower.Vec.splice
#check IU1796.Lower.vec_zero
#print axioms IU1796.Lower.vec_zero
#check IU1796.Lower.thin_sub
#print axioms IU1796.Lower.thin_sub
#check IU1796.Lower.vec_max
#print axioms IU1796.Lower.vec_max
#check IU1796.Lower.price_combine
#print axioms IU1796.Lower.price_combine
#check IU1796.Lower.price_max
#print axioms IU1796.Lower.price_max
#check IU1796.Lower.price_scale
#print axioms IU1796.Lower.price_scale
#check IU1796.Lower.zero_price
#print axioms IU1796.Lower.zero_price
#check IU1796.Lower.Bound.scale
#print axioms IU1796.Lower.Bound.scale
#check IU1796.Lower.Energy.scale
#print axioms IU1796.Lower.Energy.scale
#check IU1796.Lower.Energy.account
#print axioms IU1796.Lower.Energy.account
#check IU1796.Lower.Energy.pair
#print axioms IU1796.Lower.Energy.pair
#check IU1796.Lower.Energy.unique
#print axioms IU1796.Lower.Energy.unique
#check IU1796.Lower.Vec.sum_scaled
#print axioms IU1796.Lower.Vec.sum_scaled
#check IU1796.Lower.double_positive
#print axioms IU1796.Lower.double_positive
#check IU1796.Lower.energy_clarkson
#print axioms IU1796.Lower.energy_clarkson
#check IU1796.Lower.quadratic_mix
#print axioms IU1796.Lower.quadratic_mix
#check IU1796.Lower.mix_unit
#print axioms IU1796.Lower.mix_unit
#check IU1796.Lower.bound_normalize
#print axioms IU1796.Lower.bound_normalize
#check IU1796.Lower.bound_triangle
#print axioms IU1796.Lower.bound_triangle
#check IU1796.Lower.indicator
#print axioms IU1796.Lower.indicator
#check IU1796.Lower.single_finite
#print axioms IU1796.Lower.single_finite
#check IU1796.Lower.entry_le
#print axioms IU1796.Lower.entry_le
#check IU1796.Lower.indicator_price
#print axioms IU1796.Lower.indicator_price
#check IU1796.Lower.Bound.definite
#print axioms IU1796.Lower.Bound.definite

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`PowerQuadratic1796, `PowerGap1796, `FiniteVectors1796, `VectorOps1796, `VectorSums1796, `EnergyForms1796, `PriceSplit1796, `PriceMax1796, `EnergyBounds1796, `EnergyClarkson1796, `EnergyTriangle1796, `EnergyDefinite1796]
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
  for mod in env.header.moduleNames, info in env.header.moduleData do
    let deps := String.intercalate "," (info.imports.toList.map fun imp => toString imp.module)
    logInfo m!"Reachable {mod} imports {deps}"
