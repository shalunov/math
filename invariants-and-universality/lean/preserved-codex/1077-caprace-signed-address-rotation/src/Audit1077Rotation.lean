import IU1077RotationReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.cyclicNext
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.cyclicPrev
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.tau
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rho
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.onRim
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.onExterior
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.walkCut
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.SignedFace
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.faceLabel
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.faceStart
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.SigmaOrbit
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.sigmaClass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.signedEquiv
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.RhoOrbit
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.orbitCorner
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.orbitVertex

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.prev_next
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.prev_next
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.next_prev
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.next_prev
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.prev_rev
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.prev_rev
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma_triangle
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma_triangle
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_triangle
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_triangle
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.tau_pair
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.tau_pair
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_apply
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_apply
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_inverse
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_inverse
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cycle_index
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cycle_index
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cycle_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cycle_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cycle_least
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cycle_least
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.onRim_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.onRim_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_power
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_power
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_least
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_least
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.onExterior_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.onExterior_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_power
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_power
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_least
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_least
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_singleton
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_singleton
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.first_cut
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.first_cut
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.after_cut
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.after_cut
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.cyclic_cut
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.cyclic_cut
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_walk
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_walk
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_walk
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_walk
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_continuity
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_continuity
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_continuity
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_continuity
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma_endpoints
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma_endpoints
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.sigma_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_tail
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_tail
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.faceLabel_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.faceLabel_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.faceLabel_exact
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.faceLabel_exact
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.signed_triangle
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.signed_triangle
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.signed_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.signed_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_exists
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_exists
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.zero_perimeter
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.zero_perimeter
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.positive_perimeter
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.positive_perimeter
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.finite_orbits
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.finite_orbits
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_eq_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_eq_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.tip_orbit
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.tip_orbit
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_power_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rho_power_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_respects_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_respects_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_corner
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_corner
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_tail
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_tail
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_tip
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_tip
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_image
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_image
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.no_side_orbits
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.no_side_orbits
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_contour_orbits
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_contour_orbits
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_lap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_lap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_darts
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.triangle_darts
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_lap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_lap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_darts
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_darts
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rotation_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rotation_readback

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077Rotation, `IU1077RotationCycles, `IU1077RotationWalk, `IU1077SignedFaces, `IU1077RotationOrbit, `IU1077RotationReadback]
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
