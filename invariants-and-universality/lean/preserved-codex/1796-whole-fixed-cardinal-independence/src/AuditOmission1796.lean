import OmittedBanach1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.count_graph
#print axioms IU1796.Lower.count_graph
#check IU1796.Lower.Counts.zero
#print axioms IU1796.Lower.Counts.zero
#check IU1796.Lower.Counts.succ
#print axioms IU1796.Lower.Counts.succ
#check IU1796.Lower.Counts.in_range
#print axioms IU1796.Lower.Counts.in_range
#check IU1796.Lower.Counts.next
#print axioms IU1796.Lower.Counts.next
#check IU1796.Lower.Counts.one
#print axioms IU1796.Lower.Counts.one
#check IU1796.Lower.Counts.progression
#print axioms IU1796.Lower.Counts.progression
#check IU1796.Lower.Counts.add
#print axioms IU1796.Lower.Counts.add
#check IU1796.Lower.Counts.mul
#print axioms IU1796.Lower.Counts.mul
#check IU1796.Lower.prod_ne_zero
#print axioms IU1796.Lower.prod_ne_zero
#check IU1796.Lower.ratio_set
#print axioms IU1796.Lower.ratio_set
#check IU1796.Lower.Ratio.mul
#print axioms IU1796.Lower.Ratio.mul
#check IU1796.Lower.ratio_growth
#print axioms IU1796.Lower.ratio_growth
#check IU1796.Lower.row_scale
#print axioms IU1796.Lower.row_scale
#check IU1796.Lower.uniform_sum
#print axioms IU1796.Lower.uniform_sum
#check IU1796.Lower.unmarked_sets
#print axioms IU1796.Lower.unmarked_sets
#check IU1796.Lower.site_row
#print axioms IU1796.Lower.site_row
#check IU1796.Lower.marked_thin
#print axioms IU1796.Lower.marked_thin
#check IU1796.Lower.unmarked_range
#print axioms IU1796.Lower.unmarked_range
#check IU1796.Lower.uniform_coordinates
#print axioms IU1796.Lower.uniform_coordinates
#check IU1796.Lower.thin_bound
#print axioms IU1796.Lower.thin_bound
#check IU1796.Lower.marked_bound
#print axioms IU1796.Lower.marked_bound
#check IU1796.Lower.unmarked_bound
#print axioms IU1796.Lower.unmarked_bound
#check IU1796.Lower.row_axes
#print axioms IU1796.Lower.row_axes
#check IU1796.Lower.diff_at_id
#print axioms IU1796.Lower.diff_at_id
#check IU1796.Lower.small_positive
#print axioms IU1796.Lower.small_positive
#check IU1796.Lower.banach_pattern
#print axioms IU1796.Lower.banach_pattern
#check IU1796.Lower.omitted_real
#print axioms IU1796.Lower.omitted_real
#check IU1796.Lower.lower_linear
#print axioms IU1796.Lower.lower_linear

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`CutCounts1796, `RatioSet1796, `RatioGrowth1796, `ConstantTotals1796, `UnmarkedSets1796, `RowCoordinates1796, `RowDichotomy1796, `BanachPattern1796, `OmittedBanach1796]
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
