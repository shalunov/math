import IU1077PeriodicStage
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Filling.Eligible
#print IU1077.Cap.Filling.ForceStop
#print IU1077.Cap.Filling.PowerStop
#print IU1077.Cap.Filling.PrimeTorsion
#print IU1077.Alphabet.PrimeOrbit
#print IU1077.Alphabet.SelfNormal
#print IU1077.Cap.Filling.powersTower
#check @IU1077.Cap.Filling.track_offset
#print axioms IU1077.Cap.Filling.track_offset
#check @IU1077.Cap.Filling.equal_tracks
#print axioms IU1077.Cap.Filling.equal_tracks
#check @IU1077.Spin.both_long
#print axioms IU1077.Spin.both_long
#check @IU1077.Alphabet.foot_distance
#print axioms IU1077.Alphabet.foot_distance
#check @IU1077.Alphabet.view_near
#print axioms IU1077.Alphabet.view_near
#check @IU1077.Alphabet.view_proj
#print axioms IU1077.Alphabet.view_proj
#check @IU1077.Cap.Filling.parallel_lift
#print axioms IU1077.Cap.Filling.parallel_lift
#check @IU1077.Cap.Filling.small_new_normalizer
#print axioms IU1077.Cap.Filling.small_new_normalizer
#check @IU1077.Alphabet.short_residue
#print axioms IU1077.Alphabet.short_residue
#check @IU1077.Alphabet.bands
#print axioms IU1077.Alphabet.bands
#check @IU1077.Alphabet.difference_bound
#print axioms IU1077.Alphabet.difference_bound
#check @IU1077.Cap.Filling.eventually_new
#print axioms IU1077.Cap.Filling.eventually_new
#check @IU1077.Alphabet.short_torsion
#print axioms IU1077.Alphabet.short_torsion
#check @IU1077.Alphabet.bounded_torsion
#print axioms IU1077.Alphabet.bounded_torsion
#check @IU1077.Cap.Filling.old_prime
#print axioms IU1077.Cap.Filling.old_prime
#check @IU1077.Cap.Filling.old_normalizer
#print axioms IU1077.Cap.Filling.old_normalizer
#check @IU1077.Cap.Filling.old_lift
#print axioms IU1077.Cap.Filling.old_lift
#check @IU1077.Alphabet.PrimeOrbit.regular
#print axioms IU1077.Alphabet.PrimeOrbit.regular
#check @IU1077.Alphabet.PrimeOrbit.eq_power
#print axioms IU1077.Alphabet.PrimeOrbit.eq_power
#check @IU1077.Alphabet.PrimeOrbit.power
#print axioms IU1077.Alphabet.PrimeOrbit.power
#check @IU1077.Alphabet.PrimeOrbit.image
#print axioms IU1077.Alphabet.PrimeOrbit.image
#check @IU1077.Alphabet.PrimeOrbit.conjugate
#print axioms IU1077.Alphabet.PrimeOrbit.conjugate
#check @IU1077.Alphabet.slot_member
#print axioms IU1077.Alphabet.slot_member
#check @IU1077.Alphabet.slot_inj
#print axioms IU1077.Alphabet.slot_inj
#check @IU1077.Alphabet.slot_meet
#print axioms IU1077.Alphabet.slot_meet
#check @IU1077.Alphabet.missing_one
#print axioms IU1077.Alphabet.missing_one
#check @IU1077.Alphabet.slot_card
#print axioms IU1077.Alphabet.slot_card
#check @IU1077.Alphabet.slot_large
#print axioms IU1077.Alphabet.slot_large
#check @IU1077.Alphabet.slot_onto
#print axioms IU1077.Alphabet.slot_onto
#check @IU1077.Alphabet.finite_orbits
#print axioms IU1077.Alphabet.finite_orbits
#check @IU1077.Cap.Filling.mixed_finite
#print axioms IU1077.Cap.Filling.mixed_finite
#check @IU1077.Cap.Filling.mixed_commute
#print axioms IU1077.Cap.Filling.mixed_commute
#check @IU1077.Cap.Filling.mixed_classes
#print axioms IU1077.Cap.Filling.mixed_classes
#check @IU1077.Cap.Filling.eventual_torsion
#print axioms IU1077.Cap.Filling.eventual_torsion
#check @IU1077.Cap.Filling.power_ready
#print axioms IU1077.Cap.Filling.power_ready
#check @IU1077.Cap.Filling.protected_stage
#print axioms IU1077.Cap.Filling.protected_stage
#check @IU1077.Cap.Filling.no_power_stop
#print axioms IU1077.Cap.Filling.no_power_stop
#check @IU1077.Cap.Filling.power_request
#print axioms IU1077.Cap.Filling.power_request
#check @IU1077.Cap.Filling.forcing_failure
#print axioms IU1077.Cap.Filling.forcing_failure
#check @IU1077.Cap.Filling.row_step
#print axioms IU1077.Cap.Filling.row_step
#check @IU1077.Cap.Filling.rows_grow
#print axioms IU1077.Cap.Filling.rows_grow
#check @IU1077.Cap.Filling.power_keeps
#print axioms IU1077.Cap.Filling.power_keeps
#check @IU1077.Cap.Filling.power_tests
#print axioms IU1077.Cap.Filling.power_tests
#check @IU1077.Cap.Filling.power_period
#print axioms IU1077.Cap.Filling.power_period
#check @IU1077.Cap.Filling.limit_orbits
#print axioms IU1077.Cap.Filling.limit_orbits
#check @IU1077.Cap.Filling.periodic_stage
#print axioms IU1077.Cap.Filling.periodic_stage
#check @IU1077.Cap.Filling.periodic_seed
#print axioms IU1077.Cap.Filling.periodic_seed

open Lean in
set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077TrackOrder, `IU1077LongParallel, `IU1077FootDistance, `IU1077ParallelLift, `IU1077LiftNormalizer, `IU1077ShortResidue, `IU1077PowerBands, `IU1077NewNormalizer, `IU1077BoundedTorsion, `IU1077OldNormalizer, `IU1077OldLift, `IU1077PrimeOrbit, `IU1077OrbitSlots, `IU1077OrbitCount, `IU1077OrbitPrime, `IU1077MixedPrime, `IU1077PowerTorsion, `IU1077PowerReady, `IU1077AllPowerStages, `IU1077PowerTower, `IU1077PrimeLimit, `IU1077PeriodicStage]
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
