import AllRanks1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.ranked_formula
#print axioms IU1796.Lower.ranked_formula
#check IU1796.Lower.Ranked.row
#print axioms IU1796.Lower.Ranked.row
#check IU1796.Lower.Ranked.high
#print axioms IU1796.Lower.Ranked.high
#check IU1796.Lower.singleton_read
#print axioms IU1796.Lower.singleton_read
#check IU1796.Lower.single_bound
#print axioms IU1796.Lower.single_bound
#check IU1796.Lower.rank_zero
#print axioms IU1796.Lower.rank_zero
#check IU1796.Lower.vertex_copies
#print axioms IU1796.Lower.vertex_copies
#check IU1796.Lower.append_row
#print axioms IU1796.Lower.append_row
#check IU1796.Lower.range_map
#print axioms IU1796.Lower.range_map
#check IU1796.Lower.step_formula
#print axioms IU1796.Lower.step_formula
#check IU1796.Lower.ord_max
#print axioms IU1796.Lower.ord_max
#check IU1796.Lower.expansion
#print axioms IU1796.Lower.expansion
#check IU1796.Lower.Expanded.decode
#print axioms IU1796.Lower.Expanded.decode
#check IU1796.Lower.View.injective
#print axioms IU1796.Lower.View.injective
#check IU1796.Lower.View.point
#print axioms IU1796.Lower.View.point
#check IU1796.Lower.View.shared
#print axioms IU1796.Lower.View.shared
#check IU1796.Lower.Expanded.ranked
#print axioms IU1796.Lower.Expanded.ranked
#check IU1796.Lower.all_ranks
#print axioms IU1796.Lower.all_ranks

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`WeightedRows1796, `VertexCopies1796, `RowTools1796, `RowExpansion1796, `RankViews1796, `AllRanks1796]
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
