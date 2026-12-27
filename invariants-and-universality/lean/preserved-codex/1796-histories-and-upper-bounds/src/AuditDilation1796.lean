import DilationPass1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.same_card
#print axioms IU1796.History.same_card
#check IU1796.History.flip_card
#print axioms IU1796.History.flip_card
#check IU1796.History.card_back
#print axioms IU1796.History.card_back
#check IU1796.History.Times.one
#print axioms IU1796.History.Times.one
#check IU1796.History.Times.cancel_both
#print axioms IU1796.History.Times.cancel_both
#check IU1796.History.Times.le_of_mul
#print axioms IU1796.History.Times.le_of_mul
#check IU1796.History.factor_between
#print axioms IU1796.History.factor_between
#check IU1796.History.scaled_window
#print axioms IU1796.History.scaled_window
#check IU1796.History.CutLimit.inflate
#print axioms IU1796.History.CutLimit.inflate
#check IU1796.History.scale_components
#print axioms IU1796.History.scale_components
#check IU1796.History.unscale_block
#print axioms IU1796.History.unscale_block
#check IU1796.History.clear_factor
#print axioms IU1796.History.clear_factor
#check IU1796.History.distribute_factor
#print axioms IU1796.History.distribute_factor
#check IU1796.History.Inflates.plus
#print axioms IU1796.History.Inflates.plus
#check IU1796.History.Exponent.limit_or_gap
#print axioms IU1796.History.Exponent.limit_or_gap
#check IU1796.History.Exponent.dilation_gap
#print axioms IU1796.History.Exponent.dilation_gap
#check IU1796.History.midpoint_or_dilation
#print axioms IU1796.History.midpoint_or_dilation

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`FractionScaling1796, `ScaledWindows1796, `ScaleBlocks1796, `ScaleAddition1796, `PowerDilation1796, `DilationPass1796]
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
