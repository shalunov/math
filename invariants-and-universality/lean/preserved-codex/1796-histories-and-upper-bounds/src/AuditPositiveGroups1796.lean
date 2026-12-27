import PositiveGroups1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.HausdorffGroup.sin
#print axioms IU1796.History.HausdorffGroup.sin
#check IU1796.History.metric_sin
#print axioms IU1796.History.metric_sin
#check IU1796.History.abelian_factor
#print axioms IU1796.History.abelian_factor
#check IU1796.History.local_abelian_map
#print axioms IU1796.History.local_abelian_map
#check IU1796.History.abelian_coordinates
#print axioms IU1796.History.abelian_coordinates
#check IU1796.History.grid_upper
#print axioms IU1796.History.grid_upper
#check IU1796.History.grid_abelian
#print axioms IU1796.History.grid_abelian
#check IU1796.History.grid_receives
#print axioms IU1796.History.grid_receives
#check IU1796.History.abelian_power
#print axioms IU1796.History.abelian_power
#check IU1796.History.positive_groups
#print axioms IU1796.History.positive_groups

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`AbelianFactors1796, `AbelianCoordinates1796, `PositiveGroups1796]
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
