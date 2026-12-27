import PowerAlgebra1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.value_iff
#print axioms IU1796.History.value_iff
#check IU1796.History.take_value
#print axioms IU1796.History.take_value
#check IU1796.History.FrameModel.values
#print axioms IU1796.History.FrameModel.values
#check IU1796.History.FrameModel.assign
#print axioms IU1796.History.FrameModel.assign
#check IU1796.History.FrameModel.compute
#print axioms IU1796.History.FrameModel.compute
#check IU1796.History.FrameModel.coordinate
#print axioms IU1796.History.FrameModel.coordinate
#check IU1796.History.frame_algebra
#print axioms IU1796.History.frame_algebra
#check IU1796.History.regular_iff
#print axioms IU1796.History.regular_iff
#check IU1796.History.assoc
#print axioms IU1796.History.assoc
#check IU1796.History.turn_product
#print axioms IU1796.History.turn_product
#check IU1796.History.RegularAt.product
#print axioms IU1796.History.RegularAt.product
#check IU1796.History.BiRegular.product
#print axioms IU1796.History.BiRegular.product
#check IU1796.History.RegularAt.congr
#print axioms IU1796.History.RegularAt.congr
#check IU1796.History.BiRegular.inverse
#print axioms IU1796.History.BiRegular.inverse
#check IU1796.History.BiRegular.constant
#print axioms IU1796.History.BiRegular.constant
#check IU1796.History.regular_part
#print axioms IU1796.History.regular_part
#check IU1796.History.regular_carrier
#print axioms IU1796.History.regular_carrier
#check IU1796.History.Pointwise.group
#print axioms IU1796.History.Pointwise.group

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`FrameValues1796, `FrameAlgebra1796, `UniformElements1796, `RegularCarrier1796, `PowerAlgebra1796]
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
