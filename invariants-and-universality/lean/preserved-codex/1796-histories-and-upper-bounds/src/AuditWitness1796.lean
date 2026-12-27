import DiagramTruth1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.Block.extend
#print axioms IU1796.History.Block.extend
#check IU1796.History.Block.excludes
#print axioms IU1796.History.Block.excludes
#check IU1796.History.first_difference
#print axioms IU1796.History.first_difference
#check IU1796.History.Initial.conflict
#print axioms IU1796.History.Initial.conflict
#check IU1796.History.Initial.chain
#print axioms IU1796.History.Initial.chain
#check IU1796.History.greatest_initial
#print axioms IU1796.History.greatest_initial
#check IU1796.History.Initial.insert
#print axioms IU1796.History.Initial.insert
#check IU1796.History.maximal_fip
#print axioms IU1796.History.maximal_fip
#check IU1796.History.MaxFIP.sub
#print axioms IU1796.History.MaxFIP.sub
#check IU1796.History.MaxFIP.force
#print axioms IU1796.History.MaxFIP.force
#check IU1796.History.MaxFIP.top
#print axioms IU1796.History.MaxFIP.top
#check IU1796.History.MaxFIP.up
#print axioms IU1796.History.MaxFIP.up
#check IU1796.History.MaxFIP.inter
#print axioms IU1796.History.MaxFIP.inter
#check IU1796.History.MaxFIP.either
#print axioms IU1796.History.MaxFIP.either
#check IU1796.History.Large.mono
#print axioms IU1796.History.Large.mono
#check IU1796.History.Large.both
#print axioms IU1796.History.Large.both
#check IU1796.History.Large.hit
#print axioms IU1796.History.Large.hit
#check IU1796.History.witness
#print axioms IU1796.History.witness
#check IU1796.History.image_finite
#print axioms IU1796.History.image_finite
#check IU1796.History.finite_rename
#print axioms IU1796.History.finite_rename
#check IU1796.History.Witness.forward
#print axioms IU1796.History.Witness.forward
#check IU1796.History.Witness.truth
#print axioms IU1796.History.Witness.truth

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`GreedyFamilies1796, `MaximalFamily1796, `LargeSets1796, `DiagramTruth1796]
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
