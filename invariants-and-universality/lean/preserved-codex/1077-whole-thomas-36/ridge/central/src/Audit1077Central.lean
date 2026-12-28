import IU1077Thomas36
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Printed
#print IU1077.Witness
#print IU1077.QuasiFinite
#print IU1077.FreeCentre
#print IU1077.Cap.Filling.Ledger
#print IU1077.Cap.Filling.FullLog
#print IU1077.Cap.Filling.Extension
#print IU1077.Spin.Rotation
#print IU1077.Cover.Multiplier
#print IU1077.Cover.U
#print IU1077.sigmaRel
#print IU1077.Shots
#check @IU1077.Spin.tube_stable
#print axioms IU1077.Spin.tube_stable
#check @IU1077.Spin.tube_base
#print axioms IU1077.Spin.tube_base
#check @IU1077.Spin.tube_one
#print axioms IU1077.Spin.tube_one
#check @IU1077.Spin.upstairs_mono
#print axioms IU1077.Spin.upstairs_mono
#check @IU1077.Spin.tube_grow
#print axioms IU1077.Spin.tube_grow
#check @IU1077.Spin.upstairs_control
#print axioms IU1077.Spin.upstairs_control
#check @IU1077.Spin.upstairs_contains
#print axioms IU1077.Spin.upstairs_contains
#check @IU1077.Spin.projection_faithful
#print axioms IU1077.Spin.projection_faithful
#check @IU1077.Spin.same_wheel
#print axioms IU1077.Spin.same_wheel
#check @IU1077.Spin.wheel_over
#print axioms IU1077.Spin.wheel_over
#check @IU1077.Spin.lift_independent
#print axioms IU1077.Spin.lift_independent
#check @IU1077.Cap.Filling.forget_onto
#print axioms IU1077.Cap.Filling.forget_onto
#check @IU1077.Cap.Filling.record_value
#print axioms IU1077.Cap.Filling.record_value
#check @IU1077.Cap.Filling.central_record
#print axioms IU1077.Cap.Filling.central_record
#check @IU1077.Cap.Filling.central_forget
#print axioms IU1077.Cap.Filling.central_forget
#check @IU1077.Cap.Filling.earlier
#print axioms IU1077.Cap.Filling.earlier
#check @IU1077.Cap.Filling.enlarge_domain
#print axioms IU1077.Cap.Filling.enlarge_domain
#check @IU1077.Cap.Filling.extend_record
#print axioms IU1077.Cap.Filling.extend_record
#check @IU1077.Cap.Filling.word_rotation
#print axioms IU1077.Cap.Filling.word_rotation
#check @IU1077.Cap.Filling.mixed_record
#print axioms IU1077.Cap.Filling.mixed_record
#check @IU1077.Cap.Filling.power_record
#print axioms IU1077.Cap.Filling.power_record
#check @IU1077.Cap.Filling.base_mono
#print axioms IU1077.Cap.Filling.base_mono
#check @IU1077.Cap.Filling.rich_derived
#print axioms IU1077.Cap.Filling.rich_derived
#check @IU1077.Cap.Filling.tag_coordinate
#print axioms IU1077.Cap.Filling.tag_coordinate
#check @IU1077.Cap.Filling.all_queries
#print axioms IU1077.Cap.Filling.all_queries
#check @IU1077.Cap.Filling.test_record
#print axioms IU1077.Cap.Filling.test_record
#check @IU1077.Cap.Filling.run_record
#print axioms IU1077.Cap.Filling.run_record
#check @IU1077.Cap.Filling.agenda_finite
#print axioms IU1077.Cap.Filling.agenda_finite
#check @IU1077.Cap.Filling.page_step
#print axioms IU1077.Cap.Filling.page_step
#check @IU1077.Cap.Filling.log_protected
#print axioms IU1077.Cap.Filling.log_protected
#check @IU1077.Cap.Filling.log_infinite
#print axioms IU1077.Cap.Filling.log_infinite
#check @IU1077.Cap.Filling.log_icc
#print axioms IU1077.Cap.Filling.log_icc
#check @IU1077.Cap.Filling.log_total
#print axioms IU1077.Cap.Filling.log_total
#check @IU1077.Cap.Filling.log_torsion
#print axioms IU1077.Cap.Filling.log_torsion
#check @IU1077.Cap.Filling.log_pair
#print axioms IU1077.Cap.Filling.log_pair
#check @IU1077.Cap.Filling.log_centralizer
#print axioms IU1077.Cap.Filling.log_centralizer
#check @IU1077.Cap.Filling.log_quasi
#print axioms IU1077.Cap.Filling.log_quasi
#check @IU1077.Cap.Filling.faithful_coordinates
#print axioms IU1077.Cap.Filling.faithful_coordinates
#check @IU1077.Cap.Filling.range_coordinates
#print axioms IU1077.Cap.Filling.range_coordinates
#check @IU1077.Cap.Filling.centre_kernel
#print axioms IU1077.Cap.Filling.centre_kernel
#check @IU1077.Cap.Filling.coordinates_derived
#print axioms IU1077.Cap.Filling.coordinates_derived
#check @IU1077.Cap.Filling.log_perfect
#print axioms IU1077.Cap.Filling.log_perfect
#check @IU1077.Cap.Filling.cover_onto_log
#print axioms IU1077.Cap.Filling.cover_onto_log
#check @IU1077.Cap.Filling.log_multiplier_onto
#print axioms IU1077.Cap.Filling.log_multiplier_onto
#check @IU1077.layer_quotients
#print axioms IU1077.layer_quotients
#check @IU1077.integral_quotient
#print axioms IU1077.integral_quotient
#check @IU1077.thomas36
#print axioms IU1077.thomas36

open Lean in
set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077LiftedWind, `IU1077TubeControl, `IU1077RotationLifts, `IU1077CentralIndependence, `IU1077RelationGraph, `IU1077RecordExtension, `IU1077MixedRotation, `IU1077MixedRecord, `IU1077PowerRecord, `IU1077MarkedCoordinates, `IU1077RecordTask, `IU1077RecordTower, `IU1077ProtectedGraph, `IU1077LogSimple, `IU1077RecordCentre, `IU1077LogCover, `IU1077MovingQuotient, `IU1077Thomas36]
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
