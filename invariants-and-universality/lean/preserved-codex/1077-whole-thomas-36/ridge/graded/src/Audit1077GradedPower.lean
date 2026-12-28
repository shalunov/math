import IU1077PowerObstructions
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Presentation.GradedPair
#print IU1077.Graded.Parameters.PureOne
#print IU1077.Graded.Parameters.powerFamily
#print IU1077.Graded.Parameters.Beyond
#print IU1077.Graded.Parameters.mixed_disk
#print IU1077.Graded.Parameters.mixed_sphere
#check @IU1077.Graded.Cancellation.subleft
#print axioms IU1077.Graded.Cancellation.subleft
#check @IU1077.Graded.Cancellation.subright
#print axioms IU1077.Graded.Cancellation.subright
#check @IU1077.Graded.Cancellation.inv_red
#print axioms IU1077.Graded.Cancellation.inv_red
#check @IU1077.Graded.Cancellation.join_ne
#print axioms IU1077.Graded.Cancellation.join_ne
#check @IU1077.Graded.Cancellation.common
#print axioms IU1077.Graded.Cancellation.common
#check @IU1077.Graded.Cancellation.common_bound
#print axioms IU1077.Graded.Cancellation.common_bound
#check @IU1077.Graded.Cancellation.edge_cut
#print axioms IU1077.Graded.Cancellation.edge_cut
#check @IU1077.Graded.Cancellation.head_step
#print axioms IU1077.Graded.Cancellation.head_step
#check @IU1077.Graded.Cancellation.letter_mem
#print axioms IU1077.Graded.Cancellation.letter_mem
#check @IU1077.Graded.Cancellation.short_arm
#print axioms IU1077.Graded.Cancellation.short_arm
#check @IU1077.Graded.Cancellation.clear_append
#print axioms IU1077.Graded.Cancellation.clear_append
#check @IU1077.Graded.Cancellation.inverse_block
#print axioms IU1077.Graded.Cancellation.inverse_block
#check @IU1077.Graded.Cancellation.arm_reduced
#print axioms IU1077.Graded.Cancellation.arm_reduced
#check @IU1077.Graded.Cancellation.start_block
#print axioms IU1077.Graded.Cancellation.start_block
#check @IU1077.Graded.Cancellation.arm_compare
#print axioms IU1077.Graded.Cancellation.arm_compare
#check @IU1077.Graded.Cancellation.arm_length
#print axioms IU1077.Graded.Cancellation.arm_length
#check @IU1077.Graded.Cancellation.arm_inverse
#print axioms IU1077.Graded.Cancellation.arm_inverse
#check @IU1077.Graded.Cancellation.compress
#print axioms IU1077.Graded.Cancellation.compress
#check @IU1077.Graded.Cancellation.arm_clash
#print axioms IU1077.Graded.Cancellation.arm_clash
#check @IU1077.Graded.Cancellation.minimal_pair
#print axioms IU1077.Graded.Cancellation.minimal_pair
#check @IU1077.Graded.Cancellation.rises_head
#print axioms IU1077.Graded.Cancellation.rises_head
#check @IU1077.Graded.Cancellation.sphere_peak
#print axioms IU1077.Graded.Cancellation.sphere_peak
#check @IU1077.Graded.Cancellation.load_at
#print axioms IU1077.Graded.Cancellation.load_at
#check @IU1077.Graded.Cancellation.lift_shortest
#print axioms IU1077.Graded.Cancellation.lift_shortest
#check @IU1077.Graded.Cancellation.slide_support
#print axioms IU1077.Graded.Cancellation.slide_support
#check @IU1077.Graded.Cancellation.slide_length
#print axioms IU1077.Graded.Cancellation.slide_length
#check @IU1077.Graded.Cancellation.no_decrease
#print axioms IU1077.Graded.Cancellation.no_decrease
#check @IU1077.Graded.Cancellation.spell_power
#print axioms IU1077.Graded.Cancellation.spell_power
#check @IU1077.Graded.Cancellation.block_reverse
#print axioms IU1077.Graded.Cancellation.block_reverse
#check @IU1077.Graded.Cancellation.letter_power
#print axioms IU1077.Graded.Cancellation.letter_power
#check @IU1077.Graded.Cancellation.conjugate_arm
#print axioms IU1077.Graded.Cancellation.conjugate_arm
#check @IU1077.Graded.Parameters.pure_one_eq
#print axioms IU1077.Graded.Parameters.pure_one_eq
#check @IU1077.Graded.Parameters.pure_one_arm
#print axioms IU1077.Graded.Parameters.pure_one_arm
#check @IU1077.Graded.Parameters.letter_twins
#print axioms IU1077.Graded.Parameters.letter_twins
#check @IU1077.Graded.Parameters.one_unique
#print axioms IU1077.Graded.Parameters.one_unique
#check @IU1077.Graded.Parameters.peak_opposed
#print axioms IU1077.Graded.Parameters.peak_opposed
#check @IU1077.Graded.Parameters.pure_one_pair
#print axioms IU1077.Graded.Parameters.pure_one_pair
#check @IU1077.Graded.Parameters.pure_one_sphere
#print axioms IU1077.Graded.Parameters.pure_one_sphere
#check @IU1077.Graded.Parameters.opposed_drop
#print axioms IU1077.Graded.Parameters.opposed_drop
#check @IU1077.Graded.Parameters.pure_one_balance
#print axioms IU1077.Graded.Parameters.pure_one_balance
#check @IU1077.Graded.Parameters.power_boundary
#print axioms IU1077.Graded.Parameters.power_boundary
#check @IU1077.Graded.Parameters.power_count
#print axioms IU1077.Graded.Parameters.power_count
#check @IU1077.Graded.Parameters.power_read_injective
#print axioms IU1077.Graded.Parameters.power_read_injective
#check @IU1077.Graded.Parameters.power_segment
#print axioms IU1077.Graded.Parameters.power_segment
#check @IU1077.Graded.Cancellation.reduced_positive
#print axioms IU1077.Graded.Cancellation.reduced_positive
#check @IU1077.Graded.Cancellation.tape_read
#print axioms IU1077.Graded.Cancellation.tape_read
#check @IU1077.Graded.Cancellation.tape_nonzero
#print axioms IU1077.Graded.Cancellation.tape_nonzero
#check @IU1077.Graded.Cancellation.repeat_letter
#print axioms IU1077.Graded.Cancellation.repeat_letter
#check @IU1077.Graded.Parameters.power_tape
#print axioms IU1077.Graded.Parameters.power_tape
#check @IU1077.Graded.Parameters.disk_more
#print axioms IU1077.Graded.Parameters.disk_more
#check @IU1077.Graded.Parameters.sphere_more
#print axioms IU1077.Graded.Parameters.sphere_more
#check @IU1077.Graded.Parameters.graded_remainder
#print axioms IU1077.Graded.Parameters.graded_remainder

open Lean in
set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077WordCuts, `IU1077WordPeak, `IU1077WordArm, `IU1077ArmCompare, `IU1077ConjugateArm, `IU1077HurwitzPeak, `IU1077PeakChain, `IU1077SlideLength, `IU1077SignedArm, `IU1077RankArms, `IU1077RankPeak, `IU1077RankCancellation, `IU1077PureCounts, `IU1077PowerIndependence, `IU1077PowerBoundary, `IU1077TapeReduction, `IU1077PowerDisk, `IU1077PowerObstructions]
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
