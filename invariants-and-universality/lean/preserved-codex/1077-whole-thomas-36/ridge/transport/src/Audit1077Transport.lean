import IU1077Delta
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Printed
#print IU1077.KazhdanExists
#print IU1077.QuasiFinite
#print IU1077.Kazhdan
#print IU1077.Cap.Filling.Stops
#print IU1077.Cap.Filling.Eligible
#check @IU1077.Spin.Marking.repeat_step
#print axioms IU1077.Spin.Marking.repeat_step
#check @IU1077.Spin.Marking.repeat_jump
#print axioms IU1077.Spin.Marking.repeat_jump
#check @IU1077.Spin.Marking.repeated
#print axioms IU1077.Spin.Marking.repeated
#check @IU1077.Spin.Marking.signal
#print axioms IU1077.Spin.Marking.signal
#check @IU1077.Spin.Marking.index_span
#print axioms IU1077.Spin.Marking.index_span
#check @IU1077.Spin.Marking.small_repeat
#print axioms IU1077.Spin.Marking.small_repeat
#check @IU1077.Spin.Marking.survives
#print axioms IU1077.Spin.Marking.survives
#check @IU1077.Spin.Marking.control_period
#print axioms IU1077.Spin.Marking.control_period
#check @IU1077.Spin.Marking.periodic_rail
#print axioms IU1077.Spin.Marking.periodic_rail
#check @IU1077.Spin.Marking.wheel_killed
#print axioms IU1077.Spin.Marking.wheel_killed
#check @IU1077.Spin.Marking.torsion_lifts
#print axioms IU1077.Spin.Marking.torsion_lifts
#check @IU1077.Spin.Marking.near_view
#print axioms IU1077.Spin.Marking.near_view
#check @IU1077.Spin.Marking.view
#print axioms IU1077.Spin.Marking.view
#check @IU1077.Spin.Marking.comparable
#print axioms IU1077.Spin.Marking.comparable
#check @IU1077.Spin.Marking.same_period
#print axioms IU1077.Spin.Marking.same_period
#check @IU1077.Spin.Marking.optimal
#print axioms IU1077.Spin.Marking.optimal
#check @IU1077.Spin.Marking.conjugator
#print axioms IU1077.Spin.Marking.conjugator
#check @IU1077.Cap.Filling.inherits_normal
#print axioms IU1077.Cap.Filling.inherits_normal
#check @IU1077.Cap.Filling.inherits_prime
#print axioms IU1077.Cap.Filling.inherits_prime
#check @IU1077.Cap.Filling.central_transfer
#print axioms IU1077.Cap.Filling.central_transfer
#check @IU1077.Cap.Filling.common_power
#print axioms IU1077.Cap.Filling.common_power
#check @IU1077.Cap.Filling.nonabelian_classes
#print axioms IU1077.Cap.Filling.nonabelian_classes
#check @IU1077.Spin.Marking.based
#print axioms IU1077.Spin.Marking.based
#check @IU1077.Spin.Marking.trivial_gap
#print axioms IU1077.Spin.Marking.trivial_gap
#check @IU1077.Spin.Marking.shift_near
#print axioms IU1077.Spin.Marking.shift_near
#check @IU1077.Spin.Marking.shift_gap
#print axioms IU1077.Spin.Marking.shift_gap
#check @IU1077.Spin.Marking.move_near
#print axioms IU1077.Spin.Marking.move_near
#check @IU1077.Spin.Marking.cut_rail
#print axioms IU1077.Spin.Marking.cut_rail
#check @IU1077.Spin.Marking.gap_turn
#print axioms IU1077.Spin.Marking.gap_turn
#check @IU1077.Spin.Marking.period_radius
#print axioms IU1077.Spin.Marking.period_radius
#check @IU1077.Spin.Marking.rail_image
#print axioms IU1077.Spin.Marking.rail_image
#check @IU1077.Spin.Marking.rail_bend
#print axioms IU1077.Spin.Marking.rail_bend
#check @IU1077.Spin.Marking.shadow
#print axioms IU1077.Spin.Marking.shadow
#check @IU1077.Spin.Marking.minimize
#print axioms IU1077.Spin.Marking.minimize
#check @IU1077.Spin.Marking.impossible
#print axioms IU1077.Spin.Marking.impossible
#check @IU1077.Spin.Marking.split_mark
#print axioms IU1077.Spin.Marking.split_mark
#check @IU1077.Spin.Marking.trim_last
#print axioms IU1077.Spin.Marking.trim_last
#check @IU1077.Spin.Marking.trim_first
#print axioms IU1077.Spin.Marking.trim_first
#check @IU1077.Spin.Marking.trim_outer
#print axioms IU1077.Spin.Marking.trim_outer
#check @IU1077.Spin.Marking.unique_long
#print axioms IU1077.Spin.Marking.unique_long
#check @IU1077.Spin.Marking.no_gap_shift
#print axioms IU1077.Spin.Marking.no_gap_shift
#check @IU1077.Spin.Marking.close_lift
#print axioms IU1077.Spin.Marking.close_lift
#check @IU1077.Spin.Marking.metric_four
#print axioms IU1077.Spin.Marking.metric_four
#check @IU1077.Cap.Filling.stage_letter
#print axioms IU1077.Cap.Filling.stage_letter
#check @IU1077.Cap.Filling.no_force_stop
#print axioms IU1077.Cap.Filling.no_force_stop
#check @IU1077.Cap.Filling.all_stages
#print axioms IU1077.Cap.Filling.all_stages
#check @IU1077.Cap.Filling.kazhdan_seed_quotient
#print axioms IU1077.Cap.Filling.kazhdan_seed_quotient
#check @IU1077.kazhdan_exists
#print axioms IU1077.kazhdan_exists
#check @IU1077.after_delta
#print axioms IU1077.after_delta

open Lean in
set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077RepeatedMarker, `IU1077MixedInfinite, `IU1077MixedPeriod, `IU1077LiftMixed, `IU1077CompareRails, `IU1077MixedConjugacy, `IU1077MixedNormal, `IU1077CentralRange, `IU1077NonabelianRange, `IU1077RailCut, `IU1077RailDiameter, `IU1077RailShadows, `IU1077RailPolygon, `IU1077RailTrim, `IU1077RailGaps, `IU1077RailClosure, `IU1077MixedMetric, `IU1077StageLetter, `IU1077KazhdanSeedQuotient, `IU1077Delta]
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
