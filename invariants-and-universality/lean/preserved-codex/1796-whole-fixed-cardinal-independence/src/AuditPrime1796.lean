import PrimeCoefficient1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.Powers.orbit
#print axioms IU1796.Lower.Powers.orbit
#check IU1796.Lower.cycle_set
#print axioms IU1796.Lower.cycle_set
#check IU1796.Lower.CycleSet.sub
#print axioms IU1796.Lower.CycleSet.sub
#check IU1796.Lower.CycleSet.unit
#print axioms IU1796.Lower.CycleSet.unit
#check IU1796.Lower.CycleSet.next
#print axioms IU1796.Lower.CycleSet.next
#check IU1796.Lower.CycleSet.mul
#print axioms IU1796.Lower.CycleSet.mul
#check IU1796.Lower.CycleSet.inv
#print axioms IU1796.Lower.CycleSet.inv
#check IU1796.Lower.CycleSet.group
#print axioms IU1796.Lower.CycleSet.group
#check IU1796.Lower.power_kernel
#print axioms IU1796.Lower.power_kernel
#check IU1796.Lower.cycle_killed
#print axioms IU1796.Lower.cycle_killed
#check IU1796.Lower.prime_coefficient
#print axioms IU1796.Lower.prime_coefficient

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`CyclicCarrier1796, `CyclicGroup1796, `PrimeCoefficient1796]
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
