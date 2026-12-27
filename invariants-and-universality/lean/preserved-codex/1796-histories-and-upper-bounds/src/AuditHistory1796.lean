import ProductHistories1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.widen
#print axioms IU1796.History.widen
#check IU1796.History.map_unique
#print axioms IU1796.History.map_unique
#check IU1796.History.Below.mono
#print axioms IU1796.History.Below.mono
#check IU1796.History.Below.le
#print axioms IU1796.History.Below.le
#check IU1796.History.Below.pow
#print axioms IU1796.History.Below.pow
#check IU1796.History.successor_below
#print axioms IU1796.History.successor_below
#check IU1796.History.Below.infinite
#print axioms IU1796.History.Below.infinite
#check IU1796.History.omega_below
#print axioms IU1796.History.omega_below
#check IU1796.History.Below.prod
#print axioms IU1796.History.Below.prod
#check IU1796.History.Below.space
#print axioms IU1796.History.Below.space
#check IU1796.History.subst_iff
#print axioms IU1796.History.subst_iff
#check IU1796.History.holds_iff
#print axioms IU1796.History.holds_iff
#check IU1796.History.succ_inside
#print axioms IU1796.History.succ_inside
#check IU1796.History.trace_exists
#print axioms IU1796.History.trace_exists
#check IU1796.History.TraceAt.eval
#print axioms IU1796.History.TraceAt.eval
#check IU1796.History.Label.unique
#print axioms IU1796.History.Label.unique
#check IU1796.History.Label.level
#print axioms IU1796.History.Label.level
#check IU1796.History.Label.transfer
#print axioms IU1796.History.Label.transfer
#check IU1796.History.Label.prefix
#print axioms IU1796.History.Label.prefix
#check IU1796.History.alphabet
#print axioms IU1796.History.alphabet
#check IU1796.History.Alphabet.name
#print axioms IU1796.History.Alphabet.name
#check IU1796.History.Naming.inj
#print axioms IU1796.History.Naming.inj
#check IU1796.History.Label.box
#print axioms IU1796.History.Label.box
#check IU1796.History.fiber_bound
#print axioms IU1796.History.fiber_bound
#check IU1796.History.Alphabet.size
#print axioms IU1796.History.Alphabet.size
#check IU1796.History.next_map
#print axioms IU1796.History.next_map
#check IU1796.History.NextSet.grows
#print axioms IU1796.History.NextSet.grows
#check IU1796.History.NextSet.bound
#print axioms IU1796.History.NextSet.bound
#check IU1796.History.System.tower
#print axioms IU1796.History.System.tower
#check IU1796.History.nested
#print axioms IU1796.History.nested
#check IU1796.History.System.hull
#print axioms IU1796.History.System.hull
#check IU1796.History.Gate.functional
#print axioms IU1796.History.Gate.functional
#check IU1796.History.empty_match
#print axioms IU1796.History.empty_match
#check IU1796.History.gate_id
#print axioms IU1796.History.gate_id
#check IU1796.History.gate_rules
#print axioms IU1796.History.gate_rules
#check IU1796.History.no_links
#print axioms IU1796.History.no_links
#check IU1796.History.instructions
#print axioms IU1796.History.instructions
#check IU1796.History.Below.common
#print axioms IU1796.History.Below.common
#check IU1796.History.semantic_hull
#print axioms IU1796.History.semantic_hull
#check IU1796.History.Calculus.semantics
#print axioms IU1796.History.Calculus.semantics
#check IU1796.History.Calculus.neg
#print axioms IU1796.History.Calculus.neg
#check IU1796.History.Calculus.join
#print axioms IU1796.History.Calculus.join
#check IU1796.History.Calculus.meet
#print axioms IU1796.History.Calculus.meet
#check IU1796.History.Counted.add
#print axioms IU1796.History.Counted.add
#check IU1796.History.ball_atoms
#print axioms IU1796.History.ball_atoms
#check IU1796.History.Defines.lift
#print axioms IU1796.History.Defines.lift
#check IU1796.History.Defines.congr
#print axioms IU1796.History.Defines.congr
#check IU1796.History.Counted.insert
#print axioms IU1796.History.Counted.insert
#check IU1796.History.Atoms.lift
#print axioms IU1796.History.Atoms.lift
#check IU1796.History.atomic_family
#print axioms IU1796.History.atomic_family
#check IU1796.History.histories
#print axioms IU1796.History.histories
#check IU1796.History.decorate
#print axioms IU1796.History.decorate
#check IU1796.History.product_histories
#print axioms IU1796.History.product_histories

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`SmallLevels1796, `InitialTheory1796, `LabelSet1796, `BinarySteps1796, `InternalHull1796, `PredicateGates1796, `SemanticHull1796, `CountableAtoms1796, `GroupAtoms1796, `ProductHistories1796]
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
