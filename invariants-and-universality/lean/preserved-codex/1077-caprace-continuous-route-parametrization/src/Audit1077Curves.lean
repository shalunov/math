import IU1077CurveReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routeDuration
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.atCenterTime

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve_continuous
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve_continuous
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve_image
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arcCurve_image
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.spokePoint_continuous
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.spokePoint_continuous
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve_continuous
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve_continuous
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve_image
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pieceCurve_image
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve_continuous
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve_continuous
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve_image
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passCurve_image
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.unit_cover_index
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.unit_cover_index
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeDuration_eq
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeDuration_eq
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeDuration_pos
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeDuration_pos
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_end
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_add
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_add
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_subset
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_subset
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_cover
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_cover
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_overlap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.passInterval_overlap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_continuous
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_continuous
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_image
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_image
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_agree
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.translatedPass_agree
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_on
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_on
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_restrict
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_restrict
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_pass_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_pass_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_paste
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_paste
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_continuous
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_continuous
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_block_image
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_block_image
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_image
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_image
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_pass_inj
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_pass_inj
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_piece
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_piece
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_ordered
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_ordered
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_closes
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_closes
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_eq_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_eq_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_inj_of_ne
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_inj_of_ne
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_half_open
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_half_open
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_center
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_center
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_intersection
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_intersection
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_between
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.routeCurve_between
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_curves
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_curves
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_parametrization
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_parametrization
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_parametrization
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_parametrization
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.surviving_curves
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.surviving_curves

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077ArcCurve, `IU1077PassCurve, `IU1077RouteTime, `IU1077PassTranslate, `IU1077RouteCurve, `IU1077CurveCollisions, `IU1077CurveCenters, `IU1077CurveReadback]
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
