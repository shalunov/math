import AbelianLists1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.base_count
#print axioms IU1796.History.base_count
#check IU1796.History.grid_count
#print axioms IU1796.History.grid_count
#check IU1796.History.dWritten
#print axioms IU1796.History.dWritten
#check IU1796.History.written
#print axioms IU1796.History.written
#check IU1796.History.dChoice
#print axioms IU1796.History.dChoice
#check IU1796.History.choose_factor
#print axioms IU1796.History.choose_factor
#check IU1796.History.good_after
#print axioms IU1796.History.good_after
#check IU1796.History.good_quotient
#print axioms IU1796.History.good_quotient
#check IU1796.History.available_factor
#print axioms IU1796.History.available_factor
#check IU1796.History.factors_at_basis
#print axioms IU1796.History.factors_at_basis
#check IU1796.History.common_factor
#print axioms IU1796.History.common_factor
#check IU1796.History.from_good
#print axioms IU1796.History.from_good
#check IU1796.History.dPowerData
#print axioms IU1796.History.dPowerData
#check IU1796.History.grid_algebra
#print axioms IU1796.History.grid_algebra
#check IU1796.History.grid_unique
#print axioms IU1796.History.grid_unique
#check IU1796.History.dInitial
#print axioms IU1796.History.dInitial
#check IU1796.History.grid_opens
#print axioms IU1796.History.grid_opens
#check IU1796.History.dPowerCode
#print axioms IU1796.History.dPowerCode
#check IU1796.History.grid_code
#print axioms IU1796.History.grid_code
#check IU1796.History.grid_at
#print axioms IU1796.History.grid_at
#check IU1796.History.abelian_lists
#print axioms IU1796.History.abelian_lists
#check IU1796.History.extension_upper_bounds
#print axioms IU1796.History.extension_upper_bounds

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`CountableGrid1796, `GoodFactor1796, `LocalFactor1796, `SmallFactorSet1796, `PowerReceiver1796, `GridAlgebra1796, `GridCarrier1796, `GridOpens1796, `PowerCodes1796, `AbelianLists1796]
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
