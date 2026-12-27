import IsometricCompression1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.signed_line
#print axioms IU1796.History.signed_line
#check IU1796.History.SignedLine.absolute
#print axioms IU1796.History.SignedLine.absolute
#check IU1796.History.signed_action
#print axioms IU1796.History.signed_action
#check IU1796.History.morph_inverse
#print axioms IU1796.History.morph_inverse
#check IU1796.History.LinearCopy.distance
#print axioms IU1796.History.LinearCopy.distance
#check IU1796.History.LinearCopy.signed
#print axioms IU1796.History.LinearCopy.signed
#check IU1796.History.SignedAction.absolute
#print axioms IU1796.History.SignedAction.absolute
#check IU1796.History.NormSpace.bounds
#print axioms IU1796.History.NormSpace.bounds
#check IU1796.History.isometric_compression
#print axioms IU1796.History.isometric_compression

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`SignedLine1796, `SignedCopies1796, `IsometricCompression1796]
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
