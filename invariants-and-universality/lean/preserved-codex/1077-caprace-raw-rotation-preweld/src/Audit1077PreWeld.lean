import IU1077PreWeldReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.RawOnly
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.PreWeld
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.preClass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.preOrbit
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.WeldReach
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.preRep

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.preClass_eq
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.preClass_eq
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_endpoints
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_endpoints
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_chain
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_chain
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_follows
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_follows
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_pair
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_pair
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_sigma_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_sigma_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_sigma_border
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_sigma_border
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_sigma
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_sigma
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_rim_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_rim_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_border_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_border_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_border_singleton
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_border_singleton
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_no_border
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_no_border
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_rho
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_rho
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_power
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_power
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_cycle
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_cycle
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.preOrbit_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.preOrbit_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.preOrbit_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.preOrbit_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.preOrbit_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.preOrbit_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_transport
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_transport
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_no_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_no_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_normal
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_normal
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_weld_split
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_weld_split
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_ends_ne_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_ends_ne_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_root_test
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_root_test
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.preClass_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.preClass_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_weld_split
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_weld_split
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_cut_weld_split
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_cut_weld_split
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_outside_weld
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_outside_weld
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.weldReach_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_eq
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_eq
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_orbit
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_orbit
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_surjective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_surjective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.preRep_tag
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.preRep_tag
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_rep
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.afterWeld_rep
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rep_weld_split
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rep_weld_split
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rep_outside_weld
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rep_outside_weld
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.readJoint_outside
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.readJoint_outside
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_outside_weld
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.orbit_outside_weld
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.preWeld_empty
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.preWeld_empty
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_weld_rotation
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pre_weld_rotation
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_raw_decomposition
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_raw_decomposition
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.representative_weld_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.representative_weld_readback

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077RawOnly, `IU1077RawOnlySigma, `IU1077RawOnlyOrbit, `IU1077WeldReach, `IU1077WeldJoint, `IU1077WeldRepresentatives, `IU1077PreWeldReadback]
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
