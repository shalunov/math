import RealGraphs1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.Strict.right
#print axioms IU1796.History.Strict.right
#check IU1796.History.Strict.left
#print axioms IU1796.History.Strict.left
#check IU1796.History.upper_line
#print axioms IU1796.History.upper_line
#check IU1796.History.line_small
#print axioms IU1796.History.line_small
#check IU1796.History.zero_cut
#print axioms IU1796.History.zero_cut
#check IU1796.History.cut_order
#print axioms IU1796.History.cut_order
#check IU1796.History.flip_product
#print axioms IU1796.History.flip_product
#check IU1796.History.reverse_le
#print axioms IU1796.History.reverse_le
#check IU1796.History.greater_fraction
#print axioms IU1796.History.greater_fraction
#check IU1796.History.round_bounds
#print axioms IU1796.History.round_bounds
#check IU1796.History.cut_sup
#print axioms IU1796.History.cut_sup
#check IU1796.History.times_iff
#print axioms IU1796.History.times_iff
#check IU1796.History.product_point
#print axioms IU1796.History.product_point
#check IU1796.History.times_exists
#print axioms IU1796.History.times_exists
#check IU1796.History.product_cross
#print axioms IU1796.History.product_cross
#check IU1796.History.Strict.mul
#print axioms IU1796.History.Strict.mul
#check IU1796.History.frac_ops
#print axioms IU1796.History.frac_ops
#check IU1796.History.dImage
#print axioms IU1796.History.dImage
#check IU1796.History.open_image_iff
#print axioms IU1796.History.open_image_iff
#check IU1796.History.image_cut
#print axioms IU1796.History.image_cut
#check IU1796.History.real_graph
#print axioms IU1796.History.real_graph
#check IU1796.History.positive_reals
#print axioms IU1796.History.positive_reals

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`InternalCuts1796, `InternalSuprema1796, `FractionProduct1796, `CutOperations1796, `RealGraphs1796]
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
