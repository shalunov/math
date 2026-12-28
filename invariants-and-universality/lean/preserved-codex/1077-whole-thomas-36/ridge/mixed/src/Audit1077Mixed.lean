import IU1077ProtectedMarker
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Spin.Marking
#print IU1077.Spin.Sequence
#print IU1077.Spin.Coded
#print IU1077.Spin.Marked
#print IU1077.Cap.Filling.identify
#print IU1077.Cap.Filling.LetterStop
#print IU1077.Cap.Filling.Eligible
#check @IU1077.Spin.mark_shift
#print axioms IU1077.Spin.mark_shift
#check @IU1077.Spin.moved_marks
#print axioms IU1077.Spin.moved_marks
#check @IU1077.Spin.past_next
#print axioms IU1077.Spin.past_next
#check @IU1077.Spin.past_all
#print axioms IU1077.Spin.past_all
#check @IU1077.Spin.mark_ahead
#print axioms IU1077.Spin.mark_ahead
#check @IU1077.Spin.mark_behind
#print axioms IU1077.Spin.mark_behind
#check @IU1077.Spin.mark_back
#print axioms IU1077.Spin.mark_back
#check @IU1077.Spin.mark_off
#print axioms IU1077.Spin.mark_off
#check @IU1077.Spin.marks_differ
#print axioms IU1077.Spin.marks_differ
#check @IU1077.Spin.cut_at
#print axioms IU1077.Spin.cut_at
#check @IU1077.Spin.find_cut
#print axioms IU1077.Spin.find_cut
#check @IU1077.Spin.before_cut
#print axioms IU1077.Spin.before_cut
#check @IU1077.Spin.after_cut
#print axioms IU1077.Spin.after_cut
#check @IU1077.Spin.near_jump
#print axioms IU1077.Spin.near_jump
#check @IU1077.Spin.sees
#print axioms IU1077.Spin.sees
#check @IU1077.Spin.segment_read
#print axioms IU1077.Spin.segment_read
#check @IU1077.Spin.recognize
#print axioms IU1077.Spin.recognize
#check @IU1077.Spin.same_step
#print axioms IU1077.Spin.same_step
#check @IU1077.Spin.both_steps
#print axioms IU1077.Spin.both_steps
#check @IU1077.Spin.copied
#print axioms IU1077.Spin.copied
#check @IU1077.Spin.few_marks
#print axioms IU1077.Spin.few_marks
#check @IU1077.Alphabet.sample_length
#print axioms IU1077.Alphabet.sample_length
#check @IU1077.Cap.Filling.marker_word
#print axioms IU1077.Cap.Filling.marker_word
#check @IU1077.Spin.scan_zero
#print axioms IU1077.Spin.scan_zero
#check @IU1077.Spin.scan_succ
#print axioms IU1077.Spin.scan_succ
#check @IU1077.Spin.scan_shift
#print axioms IU1077.Spin.scan_shift
#check @IU1077.Spin.scan_period
#print axioms IU1077.Spin.scan_period
#check @IU1077.Spin.phase_period
#print axioms IU1077.Spin.phase_period
#check @IU1077.Spin.phase_lt
#print axioms IU1077.Spin.phase_lt
#check @IU1077.Spin.phase_at
#print axioms IU1077.Spin.phase_at
#check @IU1077.Spin.phase_step
#print axioms IU1077.Spin.phase_step
#check @IU1077.Spin.phase_different
#print axioms IU1077.Spin.phase_different
#check @IU1077.Spin.coded_scan
#print axioms IU1077.Spin.coded_scan
#check @IU1077.Spin.scale_bound
#print axioms IU1077.Spin.scale_bound
#check @IU1077.Spin.level_bound
#print axioms IU1077.Spin.level_bound
#check @IU1077.Spin.level_eq
#print axioms IU1077.Spin.level_eq
#check @IU1077.Spin.marked_scan
#print axioms IU1077.Spin.marked_scan
#check @IU1077.Spin.sequence_of_steps
#print axioms IU1077.Spin.sequence_of_steps
#check @IU1077.Spin.final_coset
#print axioms IU1077.Spin.final_coset
#check @IU1077.Cap.Filling.marked_choices
#print axioms IU1077.Cap.Filling.marked_choices
#check @IU1077.Cap.Filling.wheel_character
#print axioms IU1077.Cap.Filling.wheel_character
#check @IU1077.Cap.Filling.rigid_wheels
#print axioms IU1077.Cap.Filling.rigid_wheels
#check @IU1077.Cap.Filling.marker_control
#print axioms IU1077.Cap.Filling.marker_control
#check @IU1077.Alphabet.cross_mark
#print axioms IU1077.Alphabet.cross_mark
#check @IU1077.Cap.Filling.marked_coset
#print axioms IU1077.Cap.Filling.marked_coset
#check @IU1077.Cap.Filling.forcing_word
#print axioms IU1077.Cap.Filling.forcing_word
#check @IU1077.Spin.Marking.units
#print axioms IU1077.Spin.Marking.units
#check @IU1077.Spin.Marking.margin
#print axioms IU1077.Spin.Marking.margin
#check @IU1077.Spin.Marking.index_cut
#print axioms IU1077.Spin.Marking.index_cut
#check @IU1077.Spin.Marking.index_eq
#print axioms IU1077.Spin.Marking.index_eq
#check @IU1077.Spin.Marking.index_mark
#print axioms IU1077.Spin.Marking.index_mark
#check @IU1077.Spin.Marking.index_period
#print axioms IU1077.Spin.Marking.index_period
#check @IU1077.Spin.Marking.at_mark
#print axioms IU1077.Spin.Marking.at_mark
#check @IU1077.Spin.Marking.project_period
#print axioms IU1077.Spin.Marking.project_period
#check @IU1077.Spin.Marking.forward
#print axioms IU1077.Spin.Marking.forward
#check @IU1077.Spin.Marking.segment
#print axioms IU1077.Spin.Marking.segment
#check @IU1077.Spin.Marking.drift
#print axioms IU1077.Spin.Marking.drift
#check @IU1077.Spin.Marking.across
#print axioms IU1077.Spin.Marking.across
#check @IU1077.Spin.Marking.few_steps
#print axioms IU1077.Spin.Marking.few_steps
#check @IU1077.Spin.Marking.project_gate
#print axioms IU1077.Spin.Marking.project_gate
#check @IU1077.Spin.Marking.origin
#print axioms IU1077.Spin.Marking.origin
#check @IU1077.Spin.Marking.post_mem
#print axioms IU1077.Spin.Marking.post_mem
#check @IU1077.Spin.Marking.rail_left
#print axioms IU1077.Spin.Marking.rail_left
#check @IU1077.Spin.Marking.post_left
#print axioms IU1077.Spin.Marking.post_left
#check @IU1077.Spin.Marking.lens_left
#print axioms IU1077.Spin.Marking.lens_left
#check @IU1077.Spin.Marking.post_jump
#print axioms IU1077.Spin.Marking.post_jump
#check @IU1077.Spin.Marking.post_gate
#print axioms IU1077.Spin.Marking.post_gate
#check @IU1077.Spin.Marking.separated
#print axioms IU1077.Spin.Marking.separated
#check @IU1077.Spin.Marking.long_shift
#print axioms IU1077.Spin.Marking.long_shift
#check @IU1077.Spin.Marking.jump_lower
#print axioms IU1077.Spin.Marking.jump_lower
#check @IU1077.Spin.Marking.long_gap
#print axioms IU1077.Spin.Marking.long_gap
#check @IU1077.Spin.Marking.lens_bound
#print axioms IU1077.Spin.Marking.lens_bound
#check @IU1077.Spin.Marking.nearer
#print axioms IU1077.Spin.Marking.nearer
#check @IU1077.Spin.Marking.turns_local
#print axioms IU1077.Spin.Marking.turns_local
#check @IU1077.Spin.Marking.ready
#print axioms IU1077.Spin.Marking.ready
#check @IU1077.Spin.Marking.kernel_cut
#print axioms IU1077.Spin.Marking.kernel_cut
#check @IU1077.Spin.Marking.marked_systole
#print axioms IU1077.Spin.Marking.marked_systole
#check @IU1077.Cap.Filling.keeps_marked
#print axioms IU1077.Cap.Filling.keeps_marked
#check @IU1077.Cap.Filling.letter_identified
#print axioms IU1077.Cap.Filling.letter_identified
#check @IU1077.Cap.Filling.protected_letter
#print axioms IU1077.Cap.Filling.protected_letter

open Lean in
set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077MarkedLine, `IU1077MarkOrder, `IU1077MarkAxis, `IU1077MarkCut, `IU1077MarkRead, `IU1077MarkAdjacency, `IU1077MarkCoding, `IU1077MarkOverlap, `IU1077PowerWindow, `IU1077LargeMarker, `IU1077MarkProduct, `IU1077MarkerCode, `IU1077MarkerSize, `IU1077MarkerGeometry, `IU1077MarkerProfiles, `IU1077MarkerRigid, `IU1077MarkerCrossing, `IU1077MarkedAxis, `IU1077MarkedCoset, `IU1077MarkGate, `IU1077MarkedGrowth, `IU1077MarkCapture, `IU1077MarkedRail, `IU1077MarkedJump, `IU1077MarkedSpin, `IU1077MarkedKernel, `IU1077ProtectedMarker]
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
