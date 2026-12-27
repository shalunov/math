import IU1077NormalReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockIndex
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOcc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.blockIndexEquiv
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.NormalCorner
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.faceTag
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.exteriorTag
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rootTag
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.blockEnds
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalBefore
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalAfter
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.NormalJoin
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.NormalQuot
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalClass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalToJoint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.IsBlockStart
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.normalEquiv
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.RepTag

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOcc_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOcc_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOcc_surjective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOcc_surjective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_local
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_local
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_interval
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_interval
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_final
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockOrigin_final
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_face
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_face
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_border
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_border
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_local_join
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_local_join
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_stem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_stem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_bank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_bank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_raw
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_raw
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_face
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_face
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_seam
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_seam
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_sound
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRead_sound
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalToJoint_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalToJoint_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalClass_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalClass_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_end
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_face
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_face
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_exterior_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_exterior_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_no_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_no_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_offset
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_offset
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut_offset
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut_offset
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_face_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_face_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_exterior_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_exterior_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutTag_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalCut_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_eval
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_eval
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_empty
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_empty
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_seam
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_seam
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_sound
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalPos_sound
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw_corner
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw_corner
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw_base
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw_base
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw_bank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw_bank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw_sound
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalRaw_sound
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_cut
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_cut
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_face
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_face
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.jointToNormal_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_left_inverse
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_left_inverse
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalToJoint_cut
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalToJoint_cut
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_right_inverse
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_right_inverse
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalEquiv_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalEquiv_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_eq_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_eq_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_cut_eq_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_cut_eq_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_empty
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_empty
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.repTag_exists
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.repTag_exists
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.repTag_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.repTag_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.repTag_inverse
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.repTag_inverse
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.repTag_eq_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.repTag_eq_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.jointRep_eq_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.jointRep_eq_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_rep_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_rep_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_rep_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_rep_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_orbit_eq_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_orbit_eq_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_rep_stem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_rep_stem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_generators
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_generators
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_occurrence_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normal_occurrence_readback
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_normal_form
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_normal_form

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077NormalOrigins, `IU1077NormalCorners, `IU1077NormalForward, `IU1077NormalStarts, `IU1077NormalSuccessor, `IU1077NormalInverse, `IU1077NormalEquiv, `IU1077NormalReps, `IU1077NormalReadback]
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
