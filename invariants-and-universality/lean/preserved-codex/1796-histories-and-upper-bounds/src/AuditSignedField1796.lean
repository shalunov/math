import RealPositiveHost1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.Parts.rep
#print axioms IU1796.History.Parts.rep
#check IU1796.History.Parts.mem
#print axioms IU1796.History.Parts.mem
#check IU1796.History.parts_of
#print axioms IU1796.History.parts_of
#check IU1796.History.Parts.unique
#print axioms IU1796.History.Parts.unique
#check IU1796.History.represent
#print axioms IU1796.History.represent
#check IU1796.History.Represents.mem
#print axioms IU1796.History.Represents.mem
#check IU1796.History.Represents.transfer
#print axioms IU1796.History.Represents.transfer
#check IU1796.History.Represents.cross
#print axioms IU1796.History.Represents.cross
#check IU1796.History.Represents.unique
#print axioms IU1796.History.Represents.unique
#check IU1796.History.part_code
#print axioms IU1796.History.part_code
#check IU1796.History.Parts.coded
#print axioms IU1796.History.Parts.coded
#check IU1796.History.rep_code
#print axioms IU1796.History.rep_code
#check IU1796.History.signed_binary
#print axioms IU1796.History.signed_binary
#check IU1796.History.sum_witness
#print axioms IU1796.History.sum_witness
#check IU1796.History.mul_witness
#print axioms IU1796.History.mul_witness
#check IU1796.History.signed_addition
#print axioms IU1796.History.signed_addition
#check IU1796.History.signed_product
#print axioms IU1796.History.signed_product
#check IU1796.History.positive_rep
#print axioms IU1796.History.positive_rep
#check IU1796.History.signed_order
#print axioms IU1796.History.signed_order
#check IU1796.History.Represents.equal
#print axioms IU1796.History.Represents.equal
#check IU1796.History.line_order
#print axioms IU1796.History.line_order
#check IU1796.History.real_line
#print axioms IU1796.History.real_line
#check IU1796.History.RealLine.compare
#print axioms IU1796.History.RealLine.compare
#check IU1796.History.RealLine.reps
#print axioms IU1796.History.RealLine.reps
#check IU1796.History.RealLine.invert
#print axioms IU1796.History.RealLine.invert
#check IU1796.History.RealLine.field
#print axioms IU1796.History.RealLine.field
#check IU1796.History.SignedOp.closed
#print axioms IU1796.History.SignedOp.closed
#check IU1796.History.RealLine.shift
#print axioms IU1796.History.RealLine.shift
#check IU1796.History.RealLine.ordered
#print axioms IU1796.History.RealLine.ordered
#check IU1796.History.RealLine.complete
#print axioms IU1796.History.RealLine.complete
#check IU1796.History.group_cancel
#print axioms IU1796.History.group_cancel
#check IU1796.History.group_switch
#print axioms IU1796.History.group_switch
#check IU1796.History.group_exchange
#print axioms IU1796.History.group_exchange
#check IU1796.History.action_sum
#print axioms IU1796.History.action_sum
#check IU1796.History.action_mul
#print axioms IU1796.History.action_mul
#check IU1796.History.action_balance
#print axioms IU1796.History.action_balance
#check IU1796.History.RealLine.module_laws
#print axioms IU1796.History.RealLine.module_laws
#check IU1796.History.RealLine.pos_add
#print axioms IU1796.History.RealLine.pos_add
#check IU1796.History.RealLine.pos_mul
#print axioms IU1796.History.RealLine.pos_mul
#check IU1796.History.RealLine.restrict
#print axioms IU1796.History.RealLine.restrict
#check IU1796.History.RealLine.recover
#print axioms IU1796.History.RealLine.recover
#check IU1796.History.RealLine.universal
#print axioms IU1796.History.RealLine.universal
#check IU1796.History.Principal.intro
#print axioms IU1796.History.Principal.intro
#check IU1796.History.Principal.one
#print axioms IU1796.History.Principal.one
#check IU1796.History.Principal.equal
#print axioms IU1796.History.Principal.equal
#check IU1796.History.Principal.add
#print axioms IU1796.History.Principal.add
#check IU1796.History.Principal.mul
#print axioms IU1796.History.Principal.mul
#check IU1796.History.unit_sum
#print axioms IU1796.History.unit_sum
#check IU1796.History.Principal.constants
#print axioms IU1796.History.Principal.constants
#check IU1796.History.RealLine.exponent
#print axioms IU1796.History.RealLine.exponent
#check IU1796.History.RealLine.absolute
#print axioms IU1796.History.RealLine.absolute
#check IU1796.History.positive_real_banach
#print axioms IU1796.History.positive_real_banach

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`SignedDifferences1796, `ArithmeticRelations1796, `SignedArithmetic1796, `SignedOrder1796, `RealFieldLaws1796, `RealOrderLaws1796, `RealCompleteness1796, `ActionBalance1796, `SignedModuleLaws1796, `RealGuest1796, `RealSubspace1796, `PrincipalArithmetic1796, `SignedConstants1796, `RealPositiveHost1796]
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
