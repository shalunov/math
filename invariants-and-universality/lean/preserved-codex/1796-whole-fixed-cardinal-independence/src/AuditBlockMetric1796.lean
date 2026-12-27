import BlockMetric1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.Fits.smaller
#print axioms IU1796.Lower.Fits.smaller
#check IU1796.Lower.fits_empty
#print axioms IU1796.Lower.fits_empty
#check IU1796.Lower.fits_single
#print axioms IU1796.Lower.fits_single
#check IU1796.Lower.compare_sets
#print axioms IU1796.Lower.compare_sets
#check IU1796.Lower.empty_one
#print axioms IU1796.Lower.empty_one
#check IU1796.Lower.one_two
#print axioms IU1796.Lower.one_two
#check IU1796.Lower.empty_two
#print axioms IU1796.Lower.empty_two
#check IU1796.Lower.two_nat
#print axioms IU1796.Lower.two_nat
#check IU1796.Lower.double_room
#print axioms IU1796.Lower.double_room
#check IU1796.Lower.pair_union
#print axioms IU1796.Lower.pair_union
#check IU1796.Lower.union_charge
#print axioms IU1796.Lower.union_charge
#check IU1796.Lower.Fits.combine
#print axioms IU1796.Lower.Fits.combine
#check IU1796.Lower.cannot_fit
#print axioms IU1796.Lower.cannot_fit
#check IU1796.Lower.dClose
#print axioms IU1796.Lower.dClose
#check IU1796.Lower.Blocks.hit
#print axioms IU1796.Lower.Blocks.hit
#check IU1796.Lower.Blocks.row
#print axioms IU1796.Lower.Blocks.row
#check IU1796.Lower.agree_at
#print axioms IU1796.Lower.agree_at
#check IU1796.Lower.near_weaken
#print axioms IU1796.Lower.near_weaken
#check IU1796.Lower.near_same
#print axioms IU1796.Lower.near_same
#check IU1796.Lower.near_swap
#print axioms IU1796.Lower.near_swap
#check IU1796.Lower.combine_rows
#print axioms IU1796.Lower.combine_rows
#check IU1796.Lower.separate_rows
#print axioms IU1796.Lower.separate_rows
#check IU1796.Lower.group_product
#print axioms IU1796.Lower.group_product
#check IU1796.Lower.block_triangle
#print axioms IU1796.Lower.block_triangle
#check IU1796.Lower.block_product
#print axioms IU1796.Lower.block_product
#check IU1796.Lower.block_inverse
#print axioms IU1796.Lower.block_inverse
#check IU1796.Lower.open_rows
#print axioms IU1796.Lower.open_rows
#check IU1796.Lower.row_interior
#print axioms IU1796.Lower.row_interior
#check IU1796.Lower.nat_upper
#print axioms IU1796.Lower.nat_upper
#check IU1796.Lower.row_group_topology
#print axioms IU1796.Lower.row_group_topology
#check IU1796.Lower.row_metrizable
#print axioms IU1796.Lower.row_metrizable

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`RowBudget1796, `BudgetUnion1796, `BlockCloseness1796, `BlockRelations1796, `UniformBlocks1796, `RowTopology1796, `BlockMetric1796]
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
