import RealLists1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.countable_pair
#print axioms IU1796.History.countable_pair
#check IU1796.History.double_power
#print axioms IU1796.History.double_power
#check IU1796.History.power_low
#print axioms IU1796.History.power_low
#check IU1796.History.diagram_power
#print axioms IU1796.History.diagram_power
#check IU1796.History.metric_roster
#print axioms IU1796.History.metric_roster
#check IU1796.History.count_image
#print axioms IU1796.History.count_image
#check IU1796.History.retop
#print axioms IU1796.History.retop
#check IU1796.History.metric_list
#print axioms IU1796.History.metric_list
#check IU1796.History.metric_lists
#print axioms IU1796.History.metric_lists
#check IU1796.History.norm_power
#print axioms IU1796.History.norm_power
#check IU1796.History.all_norms
#print axioms IU1796.History.all_norms
#check IU1796.History.dClosed
#print axioms IU1796.History.dClosed
#check IU1796.History.closed_rows
#print axioms IU1796.History.closed_rows
#check IU1796.History.dClosedRecord
#print axioms IU1796.History.dClosedRecord
#check IU1796.History.closed_record
#print axioms IU1796.History.closed_record
#check IU1796.History.closed_subset
#print axioms IU1796.History.closed_subset
#check IU1796.History.copy_complete
#print axioms IU1796.History.copy_complete
#check IU1796.History.signed_unique
#print axioms IU1796.History.signed_unique
#check IU1796.History.dSignRecord
#print axioms IU1796.History.dSignRecord
#check IU1796.History.sign_record
#print axioms IU1796.History.sign_record
#check IU1796.History.signed_roster
#print axioms IU1796.History.signed_roster
#check IU1796.History.banach_list
#print axioms IU1796.History.banach_list
#check IU1796.History.signed_card
#print axioms IU1796.History.signed_card
#check IU1796.History.banach_lists
#print axioms IU1796.History.banach_lists

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`PowerPair1796, `DiagramPower1796, `MetricRoster1796, `FamilyImages1796, `MetricLists1796, `ExtensionRecords1796, `CompleteFormula1796, `CompleteSet1796, `CompleteCopy1796, `SignedRecord1796, `SignedList1796, `BanachLists1796, `RealLists1796]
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
