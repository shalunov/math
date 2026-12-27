import IU1077LocalBankReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalCorner
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localNext
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localFront
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localRim
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localRear
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localPort
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localOcc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalJoin
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalVertex
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localClass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalRank
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.z
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localRep
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localRank
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localChoose
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localEquiv
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localDart
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localNode
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.faceStemDart
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.localTriangle

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_size
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_size
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_val
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_val
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_bounds
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_bounds
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_range
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_range
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_before
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_before
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_disjoint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_disjoint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_before_border
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_before_border
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_front_pos
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_front_pos
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rear_pos
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rear_pos
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rim_pos
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rim_pos
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rear_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rear_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rear_index
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rear_index
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_is_rear
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_is_rear
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_layout
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_layout
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_mates
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_mates
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rim_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rim_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_bank_exact
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_bank_exact
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_mate_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_mate_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_ports
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_ports
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rim_port
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rim_port
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_chord
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_chord
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_join_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_join_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_rep
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_rep
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_value
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_value
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_next_val
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_next_val
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_front
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_front
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_rear
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_rear
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_z_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_join_sound
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_join_sound
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rank_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rank_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rank_choose
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rank_choose
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rep_fixed
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rep_fixed
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rep_rear
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rep_rear
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_normalize
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_normalize
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_choose_rank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_choose_rank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_equiv_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_equiv_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_class_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_class_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_relation_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_relation_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rep_shape
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rep_shape
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_dart_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_dart_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_darts
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_darts
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rim_dart
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rim_dart
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode_first
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode_first
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode_after
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode_after
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode_get
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode_get
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.cutNode_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_runs
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_runs
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_dart_next
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_dart_next
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_join_label
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_join_label
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_endpoints
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_endpoints
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_root_label
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_root_label
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_triangle_labels
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_triangle_labels
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_root_rank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_root_rank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_edge
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_edge
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_size
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_size
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_dart
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_dart
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_labels
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_stem_labels
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_triangle_rank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_triangle_rank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_triangle_edge
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_triangle_edge
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_triangle_distinct
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_triangle_distinct
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_zero_layout
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_zero_layout
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_zero_triangle
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_zero_triangle
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_bank_ranks
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_bank_ranks
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_bank_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_bank_readback

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077LocalPositions, `IU1077LocalMatching, `IU1077LocalJoins, `IU1077LocalQuotient, `IU1077LocalLabels, `IU1077LocalEdges, `IU1077LocalBankReadback]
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
