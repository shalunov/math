import PositiveMetric1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.index_row
#print axioms IU1796.History.index_row
#check IU1796.History.axis_map
#print axioms IU1796.History.axis_map
#check IU1796.History.row_lift
#print axioms IU1796.History.row_lift
#check IU1796.History.large_near
#print axioms IU1796.History.large_near
#check IU1796.History.guest_transfer
#print axioms IU1796.History.guest_transfer
#check IU1796.History.push_word
#print axioms IU1796.History.push_word
#check IU1796.History.Separation.words
#print axioms IU1796.History.Separation.words
#check IU1796.History.Separation.abelian
#print axioms IU1796.History.Separation.abelian
#check IU1796.History.PowerAlgebra.evaluation
#print axioms IU1796.History.PowerAlgebra.evaluation
#check IU1796.History.PowerAlgebra.words
#print axioms IU1796.History.PowerAlgebra.words
#check IU1796.History.PowerAlgebra.abelian
#print axioms IU1796.History.PowerAlgebra.abelian
#check IU1796.History.compress
#print axioms IU1796.History.compress
#check IU1796.History.compress_stage
#print axioms IU1796.History.compress_stage
#check IU1796.History.positive_metric_groups
#print axioms IU1796.History.positive_metric_groups

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`NameRows1796, `GuestTransfer1796, `WordImages1796, `SmallGroupHost1796, `PositiveMetric1796]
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
