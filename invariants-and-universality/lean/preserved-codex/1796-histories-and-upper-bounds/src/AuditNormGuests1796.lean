import AllNormGuests1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.binary_read
#print axioms IU1796.History.binary_read
#check IU1796.History.Action.read
#print axioms IU1796.History.Action.read
#check IU1796.History.RealOp.read
#print axioms IU1796.History.RealOp.read
#check IU1796.History.dScalarFormula
#print axioms IU1796.History.dScalarFormula
#check IU1796.History.scalar_iff
#print axioms IU1796.History.scalar_iff
#check IU1796.History.dNormFormula
#print axioms IU1796.History.dNormFormula
#check IU1796.History.norm_formula
#print axioms IU1796.History.norm_formula
#check IU1796.History.dSumFormula
#print axioms IU1796.History.dSumFormula
#check IU1796.History.sum_formula
#print axioms IU1796.History.sum_formula
#check IU1796.History.dMidFormula
#print axioms IU1796.History.dMidFormula
#check IU1796.History.mid_formula
#print axioms IU1796.History.mid_formula
#check IU1796.History.dRecordFormula
#print axioms IU1796.History.dRecordFormula
#check IU1796.History.record_iff
#print axioms IU1796.History.record_iff
#check IU1796.History.Records.read
#print axioms IU1796.History.Records.read
#check IU1796.History.record_box
#print axioms IU1796.History.record_box
#check IU1796.History.norm_roster
#print axioms IU1796.History.norm_roster
#check IU1796.History.copy_actions
#print axioms IU1796.History.copy_actions
#check IU1796.History.copy_scalar_laws
#print axioms IU1796.History.copy_scalar_laws
#check IU1796.History.copy_norm_space
#print axioms IU1796.History.copy_norm_space
#check IU1796.History.Records.accept
#print axioms IU1796.History.Records.accept

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`ScalarFormula1796, `NormFormula1796, `MidpointFormula1796, `NormRecords1796, `NormRoster1796, `CopyActions1796, `AllNormGuests1796]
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
