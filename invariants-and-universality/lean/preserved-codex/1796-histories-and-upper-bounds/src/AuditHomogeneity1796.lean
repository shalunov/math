import SignedMoments1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.Tables.unbounded
#print axioms IU1796.History.Tables.unbounded
#check IU1796.History.Exponent.grid
#print axioms IU1796.History.Exponent.grid
#check IU1796.History.RealOp.times_at
#print axioms IU1796.History.RealOp.times_at
#check IU1796.History.RealOp.times_comm
#print axioms IU1796.History.RealOp.times_comm
#check IU1796.History.Tables.square_small
#print axioms IU1796.History.Tables.square_small
#check IU1796.History.RealOp.lower_product
#print axioms IU1796.History.RealOp.lower_product
#check IU1796.History.shrink_factor
#print axioms IU1796.History.shrink_factor
#check IU1796.History.Tables.shrink_pair
#print axioms IU1796.History.Tables.shrink_pair
#check IU1796.History.Tables.big_power
#print axioms IU1796.History.Tables.big_power
#check IU1796.History.Exponent.edge_pick
#print axioms IU1796.History.Exponent.edge_pick
#check IU1796.History.control_factor
#print axioms IU1796.History.control_factor
#check IU1796.History.reverse_step
#print axioms IU1796.History.reverse_step
#check IU1796.History.EdgePick.control
#print axioms IU1796.History.EdgePick.control
#check IU1796.History.edge_pair
#print axioms IU1796.History.edge_pair
#check IU1796.History.Exponent.grid_upper
#print axioms IU1796.History.Exponent.grid_upper
#check IU1796.History.Exponent.pair_obstruction
#print axioms IU1796.History.Exponent.pair_obstruction
#check IU1796.History.Exponent.times_lower
#print axioms IU1796.History.Exponent.times_lower
#check IU1796.History.Exponent.common_bracket
#print axioms IU1796.History.Exponent.common_bracket
#check IU1796.History.Exponent.mul
#print axioms IU1796.History.Exponent.mul
#check IU1796.History.RealOp.distribute
#print axioms IU1796.History.RealOp.distribute
#check IU1796.History.Exponent.homogeneous_pair
#print axioms IU1796.History.Exponent.homogeneous_pair
#check IU1796.History.MomentLength.homogeneous
#print axioms IU1796.History.MomentLength.homogeneous
#check IU1796.History.positive_signed_stage
#print axioms IU1796.History.positive_signed_stage

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`GeometricGrowth1796, `ProductSeparation1796, `GridProduct1796, `EdgeBounds1796, `PowerProductBound1796, `ExponentProduct1796, `PairHomogeneity1796, `SignedMoments1796]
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
