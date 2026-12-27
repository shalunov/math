import PositiveBanachCuts1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.RealOp.times_switch
#print axioms IU1796.History.RealOp.times_switch
#check IU1796.History.RealOp.times_le
#print axioms IU1796.History.RealOp.times_le
#check IU1796.History.Coefficients.one_mul
#print axioms IU1796.History.Coefficients.one_mul
#check IU1796.History.Times.unit_cancel
#print axioms IU1796.History.Times.unit_cancel
#check IU1796.History.UpperCut.excludes
#print axioms IU1796.History.UpperCut.excludes
#check IU1796.History.inverse_cut
#print axioms IU1796.History.inverse_cut
#check IU1796.History.Coefficients.inverse
#print axioms IU1796.History.Coefficients.inverse
#check IU1796.History.unit_increment
#print axioms IU1796.History.unit_increment
#check IU1796.History.Coefficients.unit_gap
#print axioms IU1796.History.Coefficients.unit_gap
#check IU1796.History.RealOp.add_gap
#print axioms IU1796.History.RealOp.add_gap
#check IU1796.History.MagnitudeCut.unique
#print axioms IU1796.History.MagnitudeCut.unique
#check IU1796.History.MagnitudeCut.one_obj
#print axioms IU1796.History.MagnitudeCut.one_obj
#check IU1796.History.MagnitudeCut.one_mul
#print axioms IU1796.History.MagnitudeCut.one_mul
#check IU1796.History.MagnitudeCut.add_assoc
#print axioms IU1796.History.MagnitudeCut.add_assoc
#check IU1796.History.MagnitudeCut.mul_assoc
#print axioms IU1796.History.MagnitudeCut.mul_assoc
#check IU1796.History.MagnitudeCut.mul_comm
#print axioms IU1796.History.MagnitudeCut.mul_comm
#check IU1796.History.MagnitudeCut.balance
#print axioms IU1796.History.MagnitudeCut.balance
#check IU1796.History.val_refl
#print axioms IU1796.History.val_refl
#check IU1796.History.val_trans
#print axioms IU1796.History.val_trans
#check IU1796.History.val_unique
#print axioms IU1796.History.val_unique
#check IU1796.History.val_compare
#print axioms IU1796.History.val_compare
#check IU1796.History.val_zero
#print axioms IU1796.History.val_zero
#check IU1796.History.val_nonzero
#print axioms IU1796.History.val_nonzero
#check IU1796.History.val_gap
#print axioms IU1796.History.val_gap
#check IU1796.History.val_add
#print axioms IU1796.History.val_add
#check IU1796.History.val_mul
#print axioms IU1796.History.val_mul
#check IU1796.History.val_right
#print axioms IU1796.History.val_right
#check IU1796.History.val_mul_both
#print axioms IU1796.History.val_mul_both
#check IU1796.History.val_left
#print axioms IU1796.History.val_left
#check IU1796.History.val_inverse
#print axioms IU1796.History.val_inverse
#check IU1796.History.val_cancel_mul
#print axioms IU1796.History.val_cancel_mul
#check IU1796.History.val_nonvanish
#print axioms IU1796.History.val_nonvanish
#check IU1796.History.val_increment
#print axioms IU1796.History.val_increment
#check IU1796.History.val_cancel_add
#print axioms IU1796.History.val_cancel_add
#check IU1796.History.add_supremum
#print axioms IU1796.History.add_supremum
#check IU1796.History.val_diff
#print axioms IU1796.History.val_diff
#check IU1796.History.val_rearrange
#print axioms IU1796.History.val_rearrange
#check IU1796.History.val_notzero
#print axioms IU1796.History.val_notzero
#check IU1796.History.val_one_above
#print axioms IU1796.History.val_one_above
#check IU1796.History.Curve.mul
#print axioms IU1796.History.Curve.mul
#check IU1796.History.Curve.zero
#print axioms IU1796.History.Curve.zero
#check IU1796.History.Curve.positive
#print axioms IU1796.History.Curve.positive
#check IU1796.History.Curve.mono
#print axioms IU1796.History.Curve.mono
#check IU1796.History.Curve.one
#print axioms IU1796.History.Curve.one
#check IU1796.History.Curve.expand
#print axioms IU1796.History.Curve.expand
#check IU1796.History.Curve.ratio
#print axioms IU1796.History.Curve.ratio
#check IU1796.History.Curve.geometric
#print axioms IU1796.History.Curve.geometric
#check IU1796.History.Curve.chord_step
#print axioms IU1796.History.Curve.chord_step
#check IU1796.History.val_plus
#print axioms IU1796.History.val_plus
#check IU1796.History.val_product
#print axioms IU1796.History.val_product
#check IU1796.History.Curve.gap_iff
#print axioms IU1796.History.Curve.gap_iff
#check IU1796.History.Curve.max_error
#print axioms IU1796.History.Curve.max_error
#check IU1796.History.val_solve
#print axioms IU1796.History.val_solve
#check IU1796.History.chord_choice
#print axioms IU1796.History.chord_choice
#check IU1796.History.Curve.grow_error
#print axioms IU1796.History.Curve.grow_error
#check IU1796.History.Curve.chord
#print axioms IU1796.History.Curve.chord
#check IU1796.History.Curve.interpolate_ordered
#print axioms IU1796.History.Curve.interpolate_ordered
#check IU1796.History.Curve.interpolate
#print axioms IU1796.History.Curve.interpolate
#check IU1796.History.Curve.vanish
#print axioms IU1796.History.Curve.vanish
#check IU1796.History.Curve.normalize
#print axioms IU1796.History.Curve.normalize
#check IU1796.History.Curve.minkowski
#print axioms IU1796.History.Curve.minkowski
#check IU1796.History.Exponent.triangle_pair
#print axioms IU1796.History.Exponent.triangle_pair
#check IU1796.History.positive_banach_cuts
#print axioms IU1796.History.positive_banach_cuts

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`CutMultiplication1796, `CutReciprocal1796, `CutGap1796, `PositiveScalars1796, `CutOrderLaws1796, `ScalarDifferences1796, `ScalarPowerOrder1796, `GeometricChord1796, `ChordMaximum1796, `ChordLimit1796, `CutConvexity1796, `CutMinkowski1796, `PositiveBanachCuts1796]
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
