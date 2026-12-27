import AmalgamateRows1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.greatest_label
#print axioms IU1796.History.greatest_label
#check IU1796.History.MaxLevel.low
#print axioms IU1796.History.MaxLevel.low
#check IU1796.History.Spot.unique
#print axioms IU1796.History.Spot.unique
#check IU1796.History.Spot.migrate
#print axioms IU1796.History.Spot.migrate
#check IU1796.History.fits_iff
#print axioms IU1796.History.fits_iff
#check IU1796.History.same_iff
#print axioms IU1796.History.same_iff
#check IU1796.History.index_map
#print axioms IU1796.History.index_map
#check IU1796.History.Good.move
#print axioms IU1796.History.Good.move
#check IU1796.History.Removed.sub
#print axioms IU1796.History.Removed.sub
#check IU1796.History.change_one
#print axioms IU1796.History.change_one
#check IU1796.History.Removed.omit
#print axioms IU1796.History.Removed.omit
#check IU1796.History.project_slot
#print axioms IU1796.History.project_slot
#check IU1796.History.Removed.fill
#print axioms IU1796.History.Removed.fill
#check IU1796.History.Good.drop
#print axioms IU1796.History.Good.drop
#check IU1796.History.Good.project
#print axioms IU1796.History.Good.project
#check IU1796.History.Removed.restore
#print axioms IU1796.History.Removed.restore
#check IU1796.History.Good.meet
#print axioms IU1796.History.Good.meet
#check IU1796.History.merge_conditions
#print axioms IU1796.History.merge_conditions
#check IU1796.History.certificate_table
#print axioms IU1796.History.certificate_table
#check IU1796.History.Certified.special
#print axioms IU1796.History.Certified.special
#check IU1796.History.finite_insert
#print axioms IU1796.History.finite_insert
#check IU1796.History.satisfy_empty
#print axioms IU1796.History.satisfy_empty
#check IU1796.History.satisfy_step
#print axioms IU1796.History.satisfy_step
#check IU1796.History.satisfy_all
#print axioms IU1796.History.satisfy_all

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`GreatestLabel1796, `MoveConditions1796, `DeleteSlot1796, `RestoreSlot1796, `RowCertificates1796, `AmalgamateRows1796]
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
