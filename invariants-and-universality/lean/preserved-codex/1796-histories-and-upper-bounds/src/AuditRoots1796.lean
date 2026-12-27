import InternalRoots1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.unit_le_two
#print axioms IU1796.History.unit_le_two
#check IU1796.History.Exponent.unit_bound
#print axioms IU1796.History.Exponent.unit_bound
#check IU1796.History.Exponent.over_one
#print axioms IU1796.History.Exponent.over_one
#check IU1796.History.Exponent.segment
#print axioms IU1796.History.Exponent.segment
#check IU1796.History.CutSup.approx
#print axioms IU1796.History.CutSup.approx
#check IU1796.History.Exponent.root_upper
#print axioms IU1796.History.Exponent.root_upper
#check IU1796.History.Exponent.root_lower
#print axioms IU1796.History.Exponent.root_lower
#check IU1796.History.Exponent.onto
#print axioms IU1796.History.Exponent.onto
#check IU1796.History.unit_numer
#print axioms IU1796.History.unit_numer
#check IU1796.History.Tables.contract
#print axioms IU1796.History.Tables.contract
#check IU1796.History.Tables.root_output
#print axioms IU1796.History.Tables.root_output
#check IU1796.History.Exponent.reflects_order
#print axioms IU1796.History.Exponent.reflects_order
#check IU1796.History.Exponent.injective
#print axioms IU1796.History.Exponent.injective
#check IU1796.History.Exponent.root
#print axioms IU1796.History.Exponent.root

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`RootSupremum1796, `PowerSurjective1796, `RootContraction1796, `InternalRoots1796]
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
