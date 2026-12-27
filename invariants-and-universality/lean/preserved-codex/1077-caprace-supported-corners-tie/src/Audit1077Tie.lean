import IU1077TieReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.cutPoint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Splice
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Joint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.project
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.joint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rawPoint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.toSupported
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Used
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.locate
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.encode
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.CutSequence
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.fromPoint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.fromSupported
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.cornerEquiv
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.full_offset
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.full_offset
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ports_length
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ports_length
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.offset_le
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.offset_le
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occ_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occ_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_before
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_before
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_supported
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_supported
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.suffix_walk
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.suffix_walk
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ports_walk
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ports_walk
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.head_point
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.head_point
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.next_point
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.next_point
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_last
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_last
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_after
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_after
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_offset
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_offset
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_compatible
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cut_compatible
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_offset
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_offset
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_stem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_stem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_raw
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_raw
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_represent
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_represent
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawPoint_corner
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawPoint_corner
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawPoint_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawPoint_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.splice_sound
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.splice_sound
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_mem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_mem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.used_mate
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.used_mate
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Bank.indexed
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Bank.indexed
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Bank.realized
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Bank.realized
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Bank.used
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Bank.used
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Weld.used
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Weld.used
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Block.suffix_used
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Block.suffix_used
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Tie.used
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Tie.used
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.point_mem_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.point_mem_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.unique_port
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.unique_port
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_after
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_after
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_turned
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_turned
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_supported
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.encode_supported
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Bank.encoded
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Bank.encoded
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Weld.encoded
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Weld.encoded
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.face_sequence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.face_sequence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_occurs
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_occurs
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_sequence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_sequence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Block.sequence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Block.sequence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.CutSequence.suffix
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.CutSequence.suffix
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Block.first_encoded
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Block.first_encoded
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Block.next_encoded
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Block.next_encoded
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Tie.encoded
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Tie.encoded
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.fromPoint_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.fromPoint_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.fromPoint_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.fromPoint_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_left
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_left
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_right
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_right
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.toPoint_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.splice_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.splice_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.tie_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.tie_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exact_support
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exact_support
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_offset
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_offset
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_vertices
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.empty_vertices
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_address
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.equiv_address
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_address
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.inverse_address
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_pair
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.joint_pair
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.corner_equality
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.corner_equality
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.corner_crosswalk
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.corner_crosswalk

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077TieWalk, `IU1077TieQuotient, `IU1077TieSupport, `IU1077TieEncoding, `IU1077TieBlocks, `IU1077TieEquiv, `IU1077TieReadback]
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
