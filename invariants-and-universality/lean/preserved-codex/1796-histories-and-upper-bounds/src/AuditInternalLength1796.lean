import InternalLengthStage1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.density_of_size
#print axioms IU1796.History.density_of_size
#check IU1796.History.definite_delta
#print axioms IU1796.History.definite_delta
#check IU1796.History.density_size
#print axioms IU1796.History.density_size
#check IU1796.History.mapped_pair
#print axioms IU1796.History.mapped_pair
#check IU1796.History.Compressed.dense
#print axioms IU1796.History.Compressed.dense
#check IU1796.History.internal_length_stage
#print axioms IU1796.History.internal_length_stage

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`NormDensity1796, `DenseCopies1796, `InternalLengthStage1796]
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
