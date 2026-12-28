import IU1077RidgeReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Filling.Eligible
#print IU1077.Cap.Filling.identify
#print IU1077.Cap.Filling.LetterStop
#print IU1077.Cap.Filling.TwoStop
#print IU1077.Cap.Filling.ProperPair
#print IU1077.Cap.Filling.Full
#print IU1077.Printed
#print IU1077.KazhdanExists
#print IU1077.MonsterExists
#check @IU1077.Alphabet.torsion_fold
#print axioms IU1077.Alphabet.torsion_fold
#check @IU1077.Alphabet.fold_at
#print axioms IU1077.Alphabet.fold_at
#check @IU1077.Alphabet.folded_ends
#print axioms IU1077.Alphabet.folded_ends
#check @IU1077.Alphabet.folded_middle
#print axioms IU1077.Alphabet.folded_middle
#check @IU1077.Alphabet.fold_displacement
#print axioms IU1077.Alphabet.fold_displacement
#check @IU1077.Alphabet.finite_fold
#print axioms IU1077.Alphabet.finite_fold
#check @IU1077.Alphabet.infinite_member
#print axioms IU1077.Alphabet.infinite_member
#check @IU1077.Cap.Filling.inf_image
#print axioms IU1077.Cap.Filling.inf_image
#check @IU1077.Cap.Filling.subgroup_axes
#print axioms IU1077.Cap.Filling.subgroup_axes
#check @IU1077.Cap.Filling.stage_eq
#print axioms IU1077.Cap.Filling.stage_eq
#check @IU1077.Cap.Filling.add_killed
#print axioms IU1077.Cap.Filling.add_killed
#check @IU1077.Cap.Filling.add_insert
#print axioms IU1077.Cap.Filling.add_insert
#check @IU1077.Cap.Filling.assign_more
#print axioms IU1077.Cap.Filling.assign_more
#check @IU1077.Cap.Filling.assigned_empty
#print axioms IU1077.Cap.Filling.assigned_empty
#check @IU1077.Cap.Filling.full_assignment
#print axioms IU1077.Cap.Filling.full_assignment
#check @IU1077.Cap.Filling.stop_or_solve
#print axioms IU1077.Cap.Filling.stop_or_solve
#check @IU1077.Cap.Filling.finite_letters
#print axioms IU1077.Cap.Filling.finite_letters
#check @IU1077.Cap.Filling.letter_failure
#print axioms IU1077.Cap.Filling.letter_failure
#check @IU1077.Cap.Filling.single_failure
#print axioms IU1077.Cap.Filling.single_failure
#check @IU1077.Spin.spin_left
#print axioms IU1077.Spin.spin_left
#check @IU1077.Spin.return_launch
#print axioms IU1077.Spin.return_launch
#check @IU1077.Spin.flight_off
#print axioms IU1077.Spin.flight_off
#check @IU1077.Spin.flight_label
#print axioms IU1077.Spin.flight_label
#check @IU1077.Spin.flight_free
#print axioms IU1077.Spin.flight_free
#check @IU1077.Spin.flight_inj
#print axioms IU1077.Spin.flight_inj
#check @IU1077.Spin.back_inj
#print axioms IU1077.Spin.back_inj
#check @IU1077.Spin.flight_regular
#print axioms IU1077.Spin.flight_regular
#check @IU1077.Spin.escape
#print axioms IU1077.Spin.escape
#check @IU1077.Spin.central_mark
#print axioms IU1077.Spin.central_mark
#check @IU1077.Cap.Filling.spin_shadows
#print axioms IU1077.Cap.Filling.spin_shadows
#check @IU1077.Cap.Filling.jump_primitive
#print axioms IU1077.Cap.Filling.jump_primitive
#check @IU1077.Cap.Filling.primitive_shift
#print axioms IU1077.Cap.Filling.primitive_shift
#check @IU1077.Cap.Filling.primitive_coset
#print axioms IU1077.Cap.Filling.primitive_coset
#check @IU1077.Cap.Filling.fillings_in_cosets
#print axioms IU1077.Cap.Filling.fillings_in_cosets
#check @IU1077.Cap.Filling.shifted_power
#print axioms IU1077.Cap.Filling.shifted_power
#check @IU1077.Cap.Filling.power_residue
#print axioms IU1077.Cap.Filling.power_residue
#check @IU1077.Cap.Filling.solve_normalized
#print axioms IU1077.Cap.Filling.solve_normalized
#check @IU1077.Cap.Filling.normal_size
#print axioms IU1077.Cap.Filling.normal_size
#check @IU1077.Cap.Filling.solve_core
#print axioms IU1077.Cap.Filling.solve_core
#check @IU1077.Cap.Filling.solve_finite_index
#print axioms IU1077.Cap.Filling.solve_finite_index
#check @IU1077.Cap.Filling.stop_index
#print axioms IU1077.Cap.Filling.stop_index
#check @IU1077.Cap.Filling.kill_normal_stop
#print axioms IU1077.Cap.Filling.kill_normal_stop
#check @IU1077.Cap.Filling.force_wrapped
#print axioms IU1077.Cap.Filling.force_wrapped
#check @IU1077.Cap.Filling.wrapped_image
#print axioms IU1077.Cap.Filling.wrapped_image
#check @IU1077.Cap.Filling.normally_generates
#print axioms IU1077.Cap.Filling.normally_generates
#check @IU1077.Cap.Filling.finite_reached
#print axioms IU1077.Cap.Filling.finite_reached
#check @IU1077.Cap.Filling.transfers
#print axioms IU1077.Cap.Filling.transfers
#check @IU1077.Cap.Filling.powers_finite
#print axioms IU1077.Cap.Filling.powers_finite
#check @IU1077.Cap.Filling.make_periodic
#print axioms IU1077.Cap.Filling.make_periodic
#check @IU1077.Cap.Filling.normal_request
#print axioms IU1077.Cap.Filling.normal_request
#check @IU1077.Cap.Filling.limit_generators
#print axioms IU1077.Cap.Filling.limit_generators
#check @IU1077.Cap.Filling.normal_next
#print axioms IU1077.Cap.Filling.normal_next
#check @IU1077.Cap.Filling.normal_carry
#print axioms IU1077.Cap.Filling.normal_carry
#check @IU1077.Cap.Filling.normal_protect
#print axioms IU1077.Cap.Filling.normal_protect
#check @IU1077.Cap.Filling.simple_periodic
#print axioms IU1077.Cap.Filling.simple_periodic
#check @IU1077.Cap.Filling.simple_seed
#print axioms IU1077.Cap.Filling.simple_seed
#check @IU1077.Cap.Filling.two_failure
#print axioms IU1077.Cap.Filling.two_failure
#check @IU1077.Cap.Filling.residual_pair
#print axioms IU1077.Cap.Filling.residual_pair
#check @IU1077.Cap.Filling.simple_gap
#print axioms IU1077.Cap.Filling.simple_gap
#check @IU1077.ridge_alternative
#print axioms IU1077.ridge_alternative

open Lean in
set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077TorsionFold, `IU1077FoldCorridor, `IU1077FoldDisplacement, `IU1077TorsionBound, `IU1077ForcingAxes, `IU1077ForceInsert, `IU1077ForcePartial, `IU1077ForceLetter, `IU1077ForceReduction, `IU1077FlightAxis, `IU1077FlightShift, `IU1077FlightCentral, `IU1077SpinPrimitive, `IU1077PrimitiveCosets, `IU1077ForceResidue, `IU1077ShiftedPower, `IU1077ForceNormalized, `IU1077ForceCore, `IU1077NormalForcing, `IU1077NormalReach, `IU1077FinitePeriod, `IU1077NormalRequest, `IU1077FullLimit, `IU1077NormalSequence, `IU1077SimplePeriod, `IU1077LetterRemainder, `IU1077ProperPair, `IU1077RidgeReadback]
  let selected : NameSet := modules.foldl (fun s n => s.insert n) {}
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  for (n,_) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !selected.contains owner then continue
    visited := visited.insert owner
    let some info := env.find? n | throwError "missing declaration {n}"
    if info.type.hasFVar || info.type.hasLooseBVars || info.type.hasMVar then
      throwError "open type on {n}"
    if let some v := info.value? then
      if v.hasFVar || v.hasLooseBVars || v.hasMVar then
        throwError "open value on {n}"
    if info.isUnsafe then throwError "unsafe declaration {n}"
    if let .axiomInfo _ := info then throwError "axiom declaration {n}"
    IO.println s!"CLOSED {owner} {n}"
    let ax ← collectAxioms n
    for a in ax do
      unless allowed.contains a do throwError "unexpected axiom {a} on {n}"
    IO.println s!"AXIOMS {owner} {n} {ax}"
    count := count + 1
  for owner in modules do
    unless visited.contains owner do throwError "missing module {owner}"
  logInfo m!"Standard axiom audit passed on {count} declarations across {modules.size} modules."
