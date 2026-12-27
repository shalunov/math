import CohenDomination1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.subset_codes
#print axioms IU1796.Lower.subset_codes
#check IU1796.Lower.no_power_injection
#print axioms IU1796.Lower.no_power_injection
#check IU1796.Lower.power_ground_bound
#print axioms IU1796.Lower.power_ground_bound
#check IU1796.Lower.list_dichotomy
#print axioms IU1796.Lower.list_dichotomy
#check IU1796.Lower.extension_power_next
#print axioms IU1796.Lower.extension_power_next
#check IU1796.Lower.possible_sections
#print axioms IU1796.Lower.possible_sections
#check IU1796.Lower.countable_strict_bound
#print axioms IU1796.Lower.countable_strict_bound
#check IU1796.Lower.ground_majorant
#print axioms IU1796.Lower.ground_majorant
#check IU1796.Lower.precompose
#print axioms IU1796.Lower.precompose
#check IU1796.Lower.extend_injection
#print axioms IU1796.Lower.extend_injection
#check IU1796.Lower.pull_majorants
#print axioms IU1796.Lower.pull_majorants
#check IU1796.Lower.first_below
#print axioms IU1796.Lower.first_below
#check IU1796.Lower.cohen_domination
#print axioms IU1796.Lower.cohen_domination

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`SubsetCodes1796, `ListDichotomy1796, `SectionBounds1796, `StrictRanges1796, `PullFamily1796, `CohenDomination1796]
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
