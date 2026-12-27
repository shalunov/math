import IU1077OccurrenceReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.indexTurn
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rawNeighbor
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rawMate
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.T
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.OccurrenceMove
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rankTag
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.firstSlot
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rearSlot
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.OccurrenceQuot
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.occClass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.nonrootEquiv
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceMap
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceEquiv

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_face
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_face
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_border
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_border
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_border_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_border_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_border_singleton
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.blockNext_border_singleton
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.normalAfter_blockNext
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.normalAfter_blockNext
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawNeighbor_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawNeighbor_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawNeighbor_twice
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawNeighbor_twice
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawMate_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawMate_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawMate_eq
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawMate_eq
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.T_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.T_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.T_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.T_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceMove_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceMove_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.T_raw
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.T_raw
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.moves_raw
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.moves_raw
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_nonroot
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_nonroot
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_cross_face
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_cross_face
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_cross_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_cross_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_local_eq
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_local_eq
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_exterior_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_exterior_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_border_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_border_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_face_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_face_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_eq_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_eq_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.firstSlot_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.firstSlot_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rearSlot_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rearSlot_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rank_slots
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.local_rank_slots
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_rank_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_rank_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.second_slot_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.second_slot_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.two_before_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.two_before_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.firstSlot_front
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.firstSlot_front
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.firstSlot_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.firstSlot_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_single
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_single
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_rim_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_rim_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_rim_other
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_rim_other
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_width_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_width_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_zero_width_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_zero_width_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.seam_moves
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.seam_moves
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_lift
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_lift
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_occurrence_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rawOnly_occurrence_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occClass_eq
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occClass_eq
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre_class
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre_class
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre_ne_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre_ne_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre_range
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occToPre_range
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceMap_bijective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceMap_bijective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceEquiv_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceEquiv_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceEquiv_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceEquiv_root
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceQuot_finite
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceQuot_finite
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrence_empty
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrence_empty
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.same_cut_slots
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.same_cut_slots
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.same_cut_bank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.same_cut_bank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceMove_bank_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrenceMove_bank_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrence_rotation
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrence_rotation
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.before_fibers
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.before_fibers
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrence_presentation
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrence_presentation

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077OccurrenceBlocks, `IU1077OccurrenceMoves, `IU1077BeforeTags, `IU1077BeforeRanks, `IU1077BeforeBoundary, `IU1077OccurrenceLift, `IU1077OccurrenceEquiv, `IU1077OccurrenceSwitch, `IU1077OccurrenceReadback]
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
