import Lean
import IU862NativeCreditFirstStrategy

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Arithmetic.numRepairChoice
#print axioms IU862.Native.Arithmetic.repairChoice_eq
#print axioms IU862.Native.Arithmetic.repairChoice_legal
#print axioms IU862.Native.Arithmetic.numReplayBit
#print axioms IU862.Native.Arithmetic.numReplayAdvance
#print axioms IU862.Native.Arithmetic.numReplayHistory
#print axioms IU862.Native.Arithmetic.fnReplayHistory
#print axioms IU862.Native.Arithmetic.fnReplayOffer
#print axioms IU862.Native.Arithmetic.fnReplayAnswer
#print axioms IU862.Native.Arithmetic.replayAdvance_step
#print axioms IU862.Native.Arithmetic.replayHist_zero
#print axioms IU862.Native.Arithmetic.replayHist_succ
#print axioms IU862.Native.Arithmetic.replayHist_in
#print axioms IU862.Native.Arithmetic.replayOffer_in
#print axioms IU862.Native.Arithmetic.replayAnswer_in
#print axioms IU862.Native.Arithmetic.replay_follows
#print axioms IU862.Native.Arithmetic.replayAnswer_raw
#print axioms IU862.Native.Arithmetic.replay_raw_tape
#print axioms IU862.Native.Arithmetic.repaired_replay_all_legal
#print axioms IU862.Native.Arithmetic.raw_replay_in_event
#print axioms IU862.Native.Arithmetic.dAcceptedPrefix
#print axioms IU862.Native.Arithmetic.accepted_prefix_step
#print axioms IU862.Native.Arithmetic.accepted_prefix_down
#print axioms IU862.Native.Arithmetic.replayHistory_local
#print axioms IU862.Native.Arithmetic.replayOffer_local
#print axioms IU862.Native.Arithmetic.accepted_prefix_local
#print axioms IU862.Native.Arithmetic.replayHistory_repair
#print axioms IU862.Native.Arithmetic.replay_before_repair
#print axioms IU862.Native.Arithmetic.replayAtCredit_eq
#print axioms IU862.Native.Arithmetic.raw_replay_legal_offer
#print axioms IU862.Native.Arithmetic.accepted_branch_wins
#print axioms IU862.Native.Arithmetic.acceptedLevel_spec
#print axioms IU862.Native.Arithmetic.vAcceptedLevel
#print axioms IU862.Native.Arithmetic.acceptedLevel_local
#print axioms IU862.Native.Arithmetic.acceptedLevel_clopen
#print axioms IU862.Native.Arithmetic.acceptedBank_graph
#print axioms IU862.Native.Arithmetic.acceptedBank_read
#print axioms IU862.Native.Arithmetic.acceptedBank_maps
#print axioms IU862.Native.Arithmetic.acceptedBank_down
#print axioms IU862.Native.Arithmetic.acceptedClosed_borel
#print axioms IU862.Native.Arithmetic.acceptedClosed_spec
#print axioms IU862.Native.Arithmetic.acceptedClosed_sub_event
#print axioms IU862.Native.Arithmetic.vWeightedAccepted
#print axioms IU862.Native.Arithmetic.creditGraphI_graph
#print axioms IU862.Native.Arithmetic.creditGraphI_read
#print axioms IU862.Native.Arithmetic.weightedAccepted_mem
#print axioms IU862.Native.Arithmetic.creditGraphI_maps
#print axioms IU862.Native.Arithmetic.announced_le_of_mem
#print axioms IU862.Native.Arithmetic.accepted_child_offer
#print axioms IU862.Native.Arithmetic.weighted_child
#print axioms IU862.Native.Arithmetic.creditGraphI_conserves
#print axioms IU862.Native.Arithmetic.creditGraphI_reject
#print axioms IU862.Native.Arithmetic.creditGraphI_accept
#print axioms IU862.Native.Arithmetic.creditGraphI_root
#print axioms IU862.Native.Arithmetic.first_player_closed_lower

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Arithmetic.numRepairChoice,
    `IU862.Native.Arithmetic.repairChoice_eq,
    `IU862.Native.Arithmetic.repairChoice_legal,
    `IU862.Native.Arithmetic.numReplayBit,
    `IU862.Native.Arithmetic.numReplayAdvance,
    `IU862.Native.Arithmetic.numReplayHistory,
    `IU862.Native.Arithmetic.fnReplayHistory,
    `IU862.Native.Arithmetic.fnReplayOffer,
    `IU862.Native.Arithmetic.fnReplayAnswer,
    `IU862.Native.Arithmetic.replayAdvance_step,
    `IU862.Native.Arithmetic.replayHist_zero,
    `IU862.Native.Arithmetic.replayHist_succ,
    `IU862.Native.Arithmetic.replayHist_in,
    `IU862.Native.Arithmetic.replayOffer_in,
    `IU862.Native.Arithmetic.replayAnswer_in,
    `IU862.Native.Arithmetic.replay_follows,
    `IU862.Native.Arithmetic.replayAnswer_raw,
    `IU862.Native.Arithmetic.replay_raw_tape,
    `IU862.Native.Arithmetic.repaired_replay_all_legal,
    `IU862.Native.Arithmetic.raw_replay_in_event,
    `IU862.Native.Arithmetic.dAcceptedPrefix,
    `IU862.Native.Arithmetic.accepted_prefix_step,
    `IU862.Native.Arithmetic.accepted_prefix_down,
    `IU862.Native.Arithmetic.replayHistory_local,
    `IU862.Native.Arithmetic.replayOffer_local,
    `IU862.Native.Arithmetic.accepted_prefix_local,
    `IU862.Native.Arithmetic.replayHistory_repair,
    `IU862.Native.Arithmetic.replay_before_repair,
    `IU862.Native.Arithmetic.replayAtCredit_eq,
    `IU862.Native.Arithmetic.raw_replay_legal_offer,
    `IU862.Native.Arithmetic.accepted_branch_wins,
    `IU862.Native.Arithmetic.acceptedLevel_spec,
    `IU862.Native.Arithmetic.vAcceptedLevel,
    `IU862.Native.Arithmetic.acceptedLevel_local,
    `IU862.Native.Arithmetic.acceptedLevel_clopen,
    `IU862.Native.Arithmetic.acceptedBank_graph,
    `IU862.Native.Arithmetic.acceptedBank_read,
    `IU862.Native.Arithmetic.acceptedBank_maps,
    `IU862.Native.Arithmetic.acceptedBank_down,
    `IU862.Native.Arithmetic.acceptedClosed_borel,
    `IU862.Native.Arithmetic.acceptedClosed_spec,
    `IU862.Native.Arithmetic.acceptedClosed_sub_event,
    `IU862.Native.Arithmetic.vWeightedAccepted,
    `IU862.Native.Arithmetic.creditGraphI_graph,
    `IU862.Native.Arithmetic.creditGraphI_read,
    `IU862.Native.Arithmetic.weightedAccepted_mem,
    `IU862.Native.Arithmetic.creditGraphI_maps,
    `IU862.Native.Arithmetic.announced_le_of_mem,
    `IU862.Native.Arithmetic.accepted_child_offer,
    `IU862.Native.Arithmetic.weighted_child,
    `IU862.Native.Arithmetic.creditGraphI_conserves,
    `IU862.Native.Arithmetic.creditGraphI_reject,
    `IU862.Native.Arithmetic.creditGraphI_accept,
    `IU862.Native.Arithmetic.creditGraphI_root,
    `IU862.Native.Arithmetic.first_player_closed_lower]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
