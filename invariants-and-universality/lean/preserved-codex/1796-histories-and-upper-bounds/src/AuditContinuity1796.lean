import PowerContinuity1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.same_radius
#print axioms IU1796.History.same_radius
#check IU1796.History.Tables.value
#print axioms IU1796.History.Tables.value
#check IU1796.History.Tables.zero
#print axioms IU1796.History.Tables.zero
#check IU1796.History.Tables.pair
#print axioms IU1796.History.Tables.pair
#check IU1796.History.Tables.compare
#print axioms IU1796.History.Tables.compare
#check IU1796.History.Tables.rise
#print axioms IU1796.History.Tables.rise
#check IU1796.History.block_pair
#print axioms IU1796.History.block_pair
#check IU1796.History.Times.mix
#print axioms IU1796.History.Times.mix
#check IU1796.History.Times.reorder
#print axioms IU1796.History.Times.reorder
#check IU1796.History.Tables.mul_iff
#print axioms IU1796.History.Tables.mul_iff
#check IU1796.History.Tables.multiply
#print axioms IU1796.History.Tables.multiply
#check IU1796.History.Tables.near
#print axioms IU1796.History.Tables.near
#check IU1796.History.Tables.dilation
#print axioms IU1796.History.Tables.dilation
#check IU1796.History.Tables.shift
#print axioms IU1796.History.Tables.shift
#check IU1796.History.nat_count_order
#print axioms IU1796.History.nat_count_order
#check IU1796.History.nat_count_eq
#print axioms IU1796.History.nat_count_eq
#check IU1796.History.Tables.unit
#print axioms IU1796.History.Tables.unit
#check IU1796.History.Tables.order
#print axioms IU1796.History.Tables.order
#check IU1796.History.layer_step
#print axioms IU1796.History.layer_step
#check IU1796.History.Times.unique
#print axioms IU1796.History.Times.unique
#check IU1796.History.Tables.tower
#print axioms IU1796.History.Tables.tower
#check IU1796.History.Tables.cross
#print axioms IU1796.History.Tables.cross
#check IU1796.History.Tables.commute
#print axioms IU1796.History.Tables.commute
#check IU1796.History.Tables.reflect
#print axioms IU1796.History.Tables.reflect
#check IU1796.History.cross_bound
#print axioms IU1796.History.cross_bound
#check IU1796.History.Tables.root_compare
#print axioms IU1796.History.Tables.root_compare
#check IU1796.History.Tables.shrink_bracket
#print axioms IU1796.History.Tables.shrink_bracket
#check IU1796.History.Tables.scaling_bound
#print axioms IU1796.History.Tables.scaling_bound
#check IU1796.History.Tables.root_mul
#print axioms IU1796.History.Tables.root_mul
#check IU1796.History.Tables.root_dilate
#print axioms IU1796.History.Tables.root_dilate
#check IU1796.History.Exponent.no_gap
#print axioms IU1796.History.Exponent.no_gap
#check IU1796.History.Exponent.continuous
#print axioms IU1796.History.Exponent.continuous
#check IU1796.History.Exponent.no_failure
#print axioms IU1796.History.Exponent.no_failure
#check IU1796.History.limit_midpoints
#print axioms IU1796.History.limit_midpoints

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`PowerValues1796, `PowerProducts1796, `ProductRows1796, `DilationChoice1796, `PowerShift1796, `PowerOrder1796, `CountLayers1796, `IterateRows1796, `CrossExponents1796, `RootComparison1796, `RootScaling1796, `PowerContinuity1796]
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
