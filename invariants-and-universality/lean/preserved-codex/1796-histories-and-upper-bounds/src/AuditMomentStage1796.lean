import PositiveMomentStage1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.tag_move
#print axioms IU1796.History.tag_move
#check IU1796.History.block_finite
#print axioms IU1796.History.block_finite
#check IU1796.History.expand_tags
#print axioms IU1796.History.expand_tags
#check IU1796.History.expanded_side
#print axioms IU1796.History.expanded_side
#check IU1796.History.radius_switch
#print axioms IU1796.History.radius_switch
#check IU1796.History.RealOp.sum_at
#print axioms IU1796.History.RealOp.sum_at
#check IU1796.History.RealOp.add_le
#print axioms IU1796.History.RealOp.add_le
#check IU1796.History.RealOp.add_comm
#print axioms IU1796.History.RealOp.add_comm
#check IU1796.History.RealOp.add_zero
#print axioms IU1796.History.RealOp.add_zero
#check IU1796.History.RealOp.add_switch
#print axioms IU1796.History.RealOp.add_switch
#check IU1796.History.RealOp.add_mix
#print axioms IU1796.History.RealOp.add_mix
#check IU1796.History.scan_increment
#print axioms IU1796.History.scan_increment
#check IU1796.History.scan_same
#print axioms IU1796.History.scan_same
#check IU1796.History.Mask.inside
#print axioms IU1796.History.Mask.inside
#check IU1796.History.Mask.outside
#print axioms IU1796.History.Mask.outside
#check IU1796.History.subtotals
#print axioms IU1796.History.subtotals
#check IU1796.History.adjoin_sub
#print axioms IU1796.History.adjoin_sub
#check IU1796.History.FiniteMoment.contributions
#print axioms IU1796.History.FiniteMoment.contributions
#check IU1796.History.finite_inside
#print axioms IU1796.History.finite_inside
#check IU1796.History.finite_subset_induction
#print axioms IU1796.History.finite_subset_induction
#check IU1796.History.four_totals
#print axioms IU1796.History.four_totals
#check IU1796.History.total_unique
#print axioms IU1796.History.total_unique
#check IU1796.History.double_code
#print axioms IU1796.History.double_code
#check IU1796.History.no_fails_addition
#print axioms IU1796.History.no_fails_addition
#check IU1796.History.root_bound_code
#print axioms IU1796.History.root_bound_code
#check IU1796.History.RootGraph.zero
#print axioms IU1796.History.RootGraph.zero
#check IU1796.History.no_fails_minkowski
#print axioms IU1796.History.no_fails_minkowski
#check IU1796.History.scale_code
#print axioms IU1796.History.scale_code
#check IU1796.History.no_fails_scaling
#print axioms IU1796.History.no_fails_scaling
#check IU1796.History.scalar_pairs
#print axioms IU1796.History.scalar_pairs
#check IU1796.History.MomentLength.clarkson
#print axioms IU1796.History.MomentLength.clarkson
#check IU1796.History.MomentLength.determined
#print axioms IU1796.History.MomentLength.determined
#check IU1796.History.positive_moment_stage
#print axioms IU1796.History.positive_moment_stage

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`TaggedBlocks1796, `ExpandedSum1796, `CutAddition1796, `ScanIncrement1796, `ScanRestrictions1796, `SubsetSums1796, `FiniteSubsetInduction1796, `FourTotals1796, `TotalAddition1796, `MinkowskiPairs1796, `ScalingPairs1796, `MomentMidpoints1796, `PositiveMomentStage1796]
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
