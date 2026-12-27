import LengthGraph1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.finite_bank
#print axioms IU1796.Lower.finite_bank
#check IU1796.Lower.bank_exists
#print axioms IU1796.Lower.bank_exists
#check IU1796.Lower.Bank.contains
#print axioms IU1796.Lower.Bank.contains
#check IU1796.Lower.vec_eq
#print axioms IU1796.Lower.vec_eq
#check IU1796.Lower.thin_code
#print axioms IU1796.Lower.thin_code
#check IU1796.Lower.score_graph
#print axioms IU1796.Lower.score_graph
#check IU1796.Lower.moment_graph
#print axioms IU1796.Lower.moment_graph
#check IU1796.Lower.price_graph
#print axioms IU1796.Lower.price_graph
#check IU1796.Lower.bounds_graph
#print axioms IU1796.Lower.bounds_graph
#check IU1796.Lower.Bound.attains
#print axioms IU1796.Lower.Bound.attains
#check IU1796.Lower.Bound.length
#print axioms IU1796.Lower.Bound.length
#check IU1796.Lower.Length.le
#print axioms IU1796.Lower.Length.le
#check IU1796.Lower.Length.unique
#print axioms IU1796.Lower.Length.unique
#check IU1796.Lower.Length.scale
#print axioms IU1796.Lower.Length.scale
#check IU1796.Lower.Length.zero
#print axioms IU1796.Lower.Length.zero
#check IU1796.Lower.Length.triangle
#print axioms IU1796.Lower.Length.triangle
#check IU1796.Lower.length_graph
#print axioms IU1796.Lower.length_graph

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`VectorCodes1796, `ScoreGraph1796, `MomentGraph1796, `PriceGraph1796, `EnergySup1796, `LengthGraph1796]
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
