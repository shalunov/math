import SamePairGroups1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.product_functions
#print axioms IU1796.Lower.product_functions
#check IU1796.Lower.small_subgroup
#print axioms IU1796.Lower.small_subgroup
#check IU1796.Lower.basis_group
#print axioms IU1796.Lower.basis_group
#check IU1796.Lower.power_projection
#print axioms IU1796.Lower.power_projection
#check IU1796.Lower.power_laws
#print axioms IU1796.Lower.power_laws
#check IU1796.Lower.power_commutes
#print axioms IU1796.Lower.power_commutes
#check IU1796.Lower.pred_lt
#print axioms IU1796.Lower.pred_lt
#check IU1796.Lower.basis_scan
#print axioms IU1796.Lower.basis_scan
#check IU1796.Lower.basis_value
#print axioms IU1796.Lower.basis_value
#check IU1796.Lower.vector_table
#print axioms IU1796.Lower.vector_table
#check IU1796.Lower.marked_small
#print axioms IU1796.Lower.marked_small
#check IU1796.Lower.unmarked_large
#print axioms IU1796.Lower.unmarked_large
#check IU1796.Lower.group_pattern
#print axioms IU1796.Lower.group_pattern
#check IU1796.Lower.group_omitted
#print axioms IU1796.Lower.group_omitted
#check IU1796.Lower.two_cases
#print axioms IU1796.Lower.two_cases
#check IU1796.Lower.boolean_coefficient
#print axioms IU1796.Lower.boolean_coefficient
#check IU1796.Lower.full_group_lists
#print axioms IU1796.Lower.full_group_lists
#check IU1796.Lower.metric_exact
#print axioms IU1796.Lower.metric_exact
#check IU1796.Lower.exact_groups
#print axioms IU1796.Lower.exact_groups
#check IU1796.Lower.positive_group_classes
#print axioms IU1796.Lower.positive_group_classes
#check IU1796.Lower.group_independence_17_9_6
#print axioms IU1796.Lower.group_independence_17_9_6

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`SmallAxes1796, `AxisGroup1796, `AxisScan1796, `RowVector1796, `MarkedRows1796, `GroupPattern1796, `TwoElement1796, `GroupCardinals1796, `SamePairGroups1796]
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
