import ExponentLaws1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.powers
#print axioms IU1796.Lower.powers
#check IU1796.Lower.Powers.mem
#print axioms IU1796.Lower.Powers.mem
#check IU1796.Lower.Powers.first
#print axioms IU1796.Lower.Powers.first
#check IU1796.Lower.group_assoc
#print axioms IU1796.Lower.group_assoc
#check IU1796.Lower.drop_inverse
#print axioms IU1796.Lower.drop_inverse
#check IU1796.Lower.Powers.comm
#print axioms IU1796.Lower.Powers.comm
#check IU1796.Lower.multiples
#print axioms IU1796.Lower.multiples
#check IU1796.Lower.prime_two
#print axioms IU1796.Lower.prime_two
#check IU1796.Lower.Powers.shift
#print axioms IU1796.Lower.Powers.shift
#check IU1796.Lower.Powers.multiple
#print axioms IU1796.Lower.Powers.multiple
#check IU1796.Lower.return_set
#print axioms IU1796.Lower.return_set
#check IU1796.Lower.select_period
#print axioms IU1796.Lower.select_period
#check IU1796.Lower.nat_pos
#print axioms IU1796.Lower.nat_pos
#check IU1796.Lower.step_le
#print axioms IU1796.Lower.step_le
#check IU1796.Lower.FirstReturn.prime
#print axioms IU1796.Lower.FirstReturn.prime
#check IU1796.Lower.Powers.inj
#print axioms IU1796.Lower.Powers.inj
#check IU1796.Lower.FirstReturn.injective
#print axioms IU1796.Lower.FirstReturn.injective
#check IU1796.Lower.FirstReturn.couple
#print axioms IU1796.Lower.FirstReturn.couple
#check IU1796.Lower.aperiodic_pair
#print axioms IU1796.Lower.aperiodic_pair
#check IU1796.Lower.Coupled.unit
#print axioms IU1796.Lower.Coupled.unit
#check IU1796.Lower.Coupled.reflect
#print axioms IU1796.Lower.Coupled.reflect
#check IU1796.Lower.Powers.forward
#print axioms IU1796.Lower.Powers.forward
#check IU1796.Lower.Powers.backward
#print axioms IU1796.Lower.Powers.backward
#check IU1796.Lower.Coupled.advance
#print axioms IU1796.Lower.Coupled.advance
#check IU1796.Lower.Coupled.retreat
#print axioms IU1796.Lower.Coupled.retreat
#check IU1796.Lower.Coupled.relation
#print axioms IU1796.Lower.Coupled.relation
#check IU1796.Lower.Coupled.scan
#print axioms IU1796.Lower.Coupled.scan
#check IU1796.Lower.mask_singleton
#print axioms IU1796.Lower.mask_singleton
#check IU1796.Lower.zip_prod
#print axioms IU1796.Lower.zip_prod
#check IU1796.Lower.interchange
#print axioms IU1796.Lower.interchange
#check IU1796.Lower.word_zip
#print axioms IU1796.Lower.word_zip
#check IU1796.Lower.mask_step
#print axioms IU1796.Lower.mask_step
#check IU1796.Lower.mask_read
#print axioms IU1796.Lower.mask_read
#check IU1796.Lower.masks
#print axioms IU1796.Lower.masks
#check IU1796.Lower.finite_variables
#print axioms IU1796.Lower.finite_variables
#check IU1796.Lower.laws_via_pairs
#print axioms IU1796.Lower.laws_via_pairs
#check IU1796.Lower.FirstReturn.identities
#print axioms IU1796.Lower.FirstReturn.identities
#check IU1796.Lower.boolean_period
#print axioms IU1796.Lower.boolean_period
#check IU1796.Lower.exponent_choice
#print axioms IU1796.Lower.exponent_choice

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`GroupPowers1796, `InternalArithmetic1796, `PrimeSelection1796, `DistinctPowers1796, `PowerPairs1796, `PairedScans1796, `WordMasks1796, `MaskProduct1796, `MaskInduction1796, `ExponentLaws1796]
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
  for mod in env.header.moduleNames, info in env.header.moduleData do
    let deps := String.intercalate "," (info.imports.toList.map fun imp => toString imp.module)
    logInfo m!"Reachable {mod} imports {deps}"
