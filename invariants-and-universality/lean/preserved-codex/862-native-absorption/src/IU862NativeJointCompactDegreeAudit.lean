import Lean
import IU862NativeDegreeClosure

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Arithmetic.dFloorProp
#print axioms IU862.Native.Arithmetic.offerFloor_spec
#print axioms IU862.Native.Arithmetic.offerFloor_pos
#print axioms IU862.Native.Arithmetic.offerFloor_mem
#print axioms IU862.Native.Arithmetic.offerFloor_below_capacity
#print axioms IU862.Native.Arithmetic.offerFloor_strict
#print axioms IU862.Native.Arithmetic.offer_near_floor
#print axioms IU862.Native.Arithmetic.upper_rational_near_cut
#print axioms IU862.Native.Arithmetic.qLt_left_of_not_lt
#print axioms IU862.Native.Arithmetic.q_add_congr_right
#print axioms IU862.Native.Arithmetic.q_add_congr_left
#print axioms IU862.Native.Arithmetic.q_add_rotate_four
#print axioms IU862.Native.Arithmetic.q_half_pair
#print axioms IU862.Native.Arithmetic.coupled_floor_cover
#print axioms IU862.Native.Arithmetic.replyOffers_spec
#print axioms IU862.Native.Arithmetic.replyOffers_selected
#print axioms IU862.Native.Arithmetic.sideFloor_mem
#print axioms IU862.Native.Arithmetic.eligible_encoded
#print axioms IU862.Native.Arithmetic.no_reply_at_floor
#print axioms IU862.Native.Arithmetic.both_floors_le_initial
#print axioms IU862.Native.Arithmetic.cut_add_rotate_four
#print axioms IU862.Native.Arithmetic.coupled_legal_split
#print axioms IU862.Native.Arithmetic.numCreditResponse
#print axioms IU862.Native.Arithmetic.creditResponse_in
#print axioms IU862.Native.Arithmetic.credit_runII_unique
#print axioms IU862.Native.Arithmetic.credit_at_prefix
#print axioms IU862.Native.Arithmetic.legal_credit_tape_prefix
#print axioms IU862.Native.Arithmetic.playLegal_same_through
#print axioms IU862.Native.Arithmetic.replaceOffer_in
#print axioms IU862.Native.Arithmetic.replyLegal_from_winning
#print axioms IU862.Native.Arithmetic.numSeqHist
#print axioms IU862.Native.Arithmetic.numSeqCredit
#print axioms IU862.Native.Arithmetic.numSeqWord
#print axioms IU862.Native.Arithmetic.seqHist_left
#print axioms IU862.Native.Arithmetic.seqHist_right
#print axioms IU862.Native.Arithmetic.seqCredit_left
#print axioms IU862.Native.Arithmetic.seqCredit_right
#print axioms IU862.Native.Arithmetic.seqWord_code
#print axioms IU862.Native.Arithmetic.rvSeqWordTape
#print axioms IU862.Native.Arithmetic.seqWordTape_bit
#print axioms IU862.Native.Arithmetic.numSeqExtend
#print axioms IU862.Native.Arithmetic.seqExtend_read
#print axioms IU862.Native.Arithmetic.seqExtend_prefix
#print axioms IU862.Native.Arithmetic.vQAddWord
#print axioms IU862.Native.Arithmetic.dPairCreditSurplus
#print axioms IU862.Native.Arithmetic.dPairFits
#print axioms IU862.Native.Arithmetic.numPairMin
#print axioms IU862.Native.Arithmetic.pairMin_spec
#print axioms IU862.Native.Arithmetic.numJointAdvance
#print axioms IU862.Native.Arithmetic.jointAdvance_step
#print axioms IU862.Native.Arithmetic.numJointRun
#print axioms IU862.Native.Arithmetic.jointRun_zero
#print axioms IU862.Native.Arithmetic.jointRun_succ
#print axioms IU862.Native.Arithmetic.JointGame.numSt
#print axioms IU862.Native.Arithmetic.JointGame.numHist
#print axioms IU862.Native.Arithmetic.JointGame.numWord
#print axioms IU862.Native.Arithmetic.JointGame.numCredit
#print axioms IU862.Native.Arithmetic.JointGame.numBest
#print axioms IU862.Native.Arithmetic.JointGame.numOffer
#print axioms IU862.Native.Arithmetic.JointGame.strategy_in
#print axioms IU862.Native.Arithmetic.JointGame.numAnswer
#print axioms IU862.Native.Arithmetic.JointGame.hist_in
#print axioms IU862.Native.Arithmetic.JointGame.offer_in
#print axioms IU862.Native.Arithmetic.JointGame.answer_in
#print axioms IU862.Native.Arithmetic.JointGame.dGood
#print axioms IU862.Native.Arithmetic.JointGame.st0
#print axioms IU862.Native.Arithmetic.JointGame.stS
#print axioms IU862.Native.Arithmetic.JointGame.hist0
#print axioms IU862.Native.Arithmetic.JointGame.histS
#print axioms IU862.Native.Arithmetic.JointGame.wordS
#print axioms IU862.Native.Arithmetic.JointGame.credit0
#print axioms IU862.Native.Arithmetic.JointGame.creditS
#print axioms IU862.Native.Arithmetic.JointGame.hist_exact
#print axioms IU862.Native.Arithmetic.JointGame.credit_exact
#print axioms IU862.Native.Arithmetic.JointGame.follows
#print axioms IU862.Native.Arithmetic.JointGame.word_read
#print axioms IU862.Native.Arithmetic.JointGame.tapeAt_succ
#print axioms IU862.Native.Arithmetic.JointGame.good_fields
#print axioms IU862.Native.Arithmetic.JointGame.word_common_prefix
#print axioms IU862.Native.Arithmetic.JointGame.legal_play_prefix
#print axioms IU862.Native.Arithmetic.encodeCredit_read_eq
#print axioms IU862.Native.Arithmetic.JointGame.replyLegal
#print axioms IU862.Native.Arithmetic.JointGame.positive_credit
#print axioms IU862.Native.Arithmetic.JointGame.surplus
#print axioms IU862.Native.Arithmetic.JointGame.extend
#print axioms IU862.Native.Arithmetic.JointGame.all_good
#print axioms IU862.Native.Arithmetic.JointGame.no_two_ii
#print axioms IU862.Native.Arithmetic.product_tapeMass_bounded
#print axioms IU862.Native.Arithmetic.compact_inner_from_internal_AD
#print axioms IU862.Native.Arithmetic.finite_good_word
#print axioms IU862.Native.Arithmetic.raw_finite_witness
#print axioms IU862.Native.Arithmetic.outer_null_is_caratheodory
#print axioms IU862.Native.Arithmetic.outer_null_either_caratheodory
#print axioms IU862.Native.Arithmetic.countableCutSum_empty
#print axioms IU862.Native.Arithmetic.outer_null_roster
#print axioms IU862.Native.Arithmetic.rowsOfTapeEvent_spec
#print axioms IU862.Native.Arithmetic.rowsOfTapeEvent_sub
#print axioms IU862.Native.Arithmetic.rowsOfTapeEvent_unflatten
#print axioms IU862.Native.Arithmetic.flatten_prefix_of_fixed_rows
#print axioms IU862.Native.Arithmetic.rowsOfTapeEvent_closed
#print axioms IU862.Native.Arithmetic.rowsOfTapeEvent_projects
#print axioms IU862.Native.Arithmetic.rowsOfTapeEvent_prefix_projects
#print axioms IU862.Native.Arithmetic.full_raw_test
#print axioms IU862.Native.Arithmetic.tensor_full_passes_finite_tests
#print axioms IU862.Native.Arithmetic.tapePrefixEvent_spec
#print axioms IU862.Native.Arithmetic.vTapePrefixEvent
#print axioms IU862.Native.Arithmetic.tapePrefixEvent_sub
#print axioms IU862.Native.Arithmetic.tapePrefixEvent_pull
#print axioms IU862.Native.Arithmetic.tensor_full_raw_complement_null
#print axioms IU862.Native.Arithmetic.badPrefixBank_graph
#print axioms IU862.Native.Arithmetic.badPrefixBank_read
#print axioms IU862.Native.Arithmetic.badPrefixBank_maps
#print axioms IU862.Native.Arithmetic.badPrefixBank_union_null
#print axioms IU862.Native.Arithmetic.passes_raw_tests_of_not_bad
#print axioms IU862.Native.Arithmetic.null_union_two
#print axioms IU862.Native.Arithmetic.positive_outside_two_null
#print axioms IU862.Native.Arithmetic.degree_null_alternative_of_compact_tests
#print axioms IU862.Native.Arithmetic.degree_measurable_of_compact_tests
#print axioms IU862.Native.Arithmetic.degree_zero_one_of_compact_tests
#print axioms IU862.Native.Arithmetic.tapePrefixEvent_complement
#print axioms IU862.Native.Arithmetic.actual_initial_law_of_compact_tests
#print axioms IU862.Native.Arithmetic.actual_prefix_cover_of_compact_tests
#print axioms IU862.Native.Arithmetic.degree_determination_from_actual_compact_test_producer

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Arithmetic.dFloorProp,
    `IU862.Native.Arithmetic.offerFloor_spec,
    `IU862.Native.Arithmetic.offerFloor_pos,
    `IU862.Native.Arithmetic.offerFloor_mem,
    `IU862.Native.Arithmetic.offerFloor_below_capacity,
    `IU862.Native.Arithmetic.offerFloor_strict,
    `IU862.Native.Arithmetic.offer_near_floor,
    `IU862.Native.Arithmetic.upper_rational_near_cut,
    `IU862.Native.Arithmetic.qLt_left_of_not_lt,
    `IU862.Native.Arithmetic.q_add_congr_right,
    `IU862.Native.Arithmetic.q_add_congr_left,
    `IU862.Native.Arithmetic.q_add_rotate_four,
    `IU862.Native.Arithmetic.q_half_pair,
    `IU862.Native.Arithmetic.coupled_floor_cover,
    `IU862.Native.Arithmetic.replyOffers_spec,
    `IU862.Native.Arithmetic.replyOffers_selected,
    `IU862.Native.Arithmetic.sideFloor_mem,
    `IU862.Native.Arithmetic.eligible_encoded,
    `IU862.Native.Arithmetic.no_reply_at_floor,
    `IU862.Native.Arithmetic.both_floors_le_initial,
    `IU862.Native.Arithmetic.cut_add_rotate_four,
    `IU862.Native.Arithmetic.coupled_legal_split,
    `IU862.Native.Arithmetic.numCreditResponse,
    `IU862.Native.Arithmetic.creditResponse_in,
    `IU862.Native.Arithmetic.credit_runII_unique,
    `IU862.Native.Arithmetic.credit_at_prefix,
    `IU862.Native.Arithmetic.legal_credit_tape_prefix,
    `IU862.Native.Arithmetic.playLegal_same_through,
    `IU862.Native.Arithmetic.replaceOffer_in,
    `IU862.Native.Arithmetic.replyLegal_from_winning,
    `IU862.Native.Arithmetic.numSeqHist,
    `IU862.Native.Arithmetic.numSeqCredit,
    `IU862.Native.Arithmetic.numSeqWord,
    `IU862.Native.Arithmetic.seqHist_left,
    `IU862.Native.Arithmetic.seqHist_right,
    `IU862.Native.Arithmetic.seqCredit_left,
    `IU862.Native.Arithmetic.seqCredit_right,
    `IU862.Native.Arithmetic.seqWord_code,
    `IU862.Native.Arithmetic.rvSeqWordTape,
    `IU862.Native.Arithmetic.seqWordTape_bit,
    `IU862.Native.Arithmetic.numSeqExtend,
    `IU862.Native.Arithmetic.seqExtend_read,
    `IU862.Native.Arithmetic.seqExtend_prefix,
    `IU862.Native.Arithmetic.vQAddWord,
    `IU862.Native.Arithmetic.dPairCreditSurplus,
    `IU862.Native.Arithmetic.dPairFits,
    `IU862.Native.Arithmetic.numPairMin,
    `IU862.Native.Arithmetic.pairMin_spec,
    `IU862.Native.Arithmetic.numJointAdvance,
    `IU862.Native.Arithmetic.jointAdvance_step,
    `IU862.Native.Arithmetic.numJointRun,
    `IU862.Native.Arithmetic.jointRun_zero,
    `IU862.Native.Arithmetic.jointRun_succ,
    `IU862.Native.Arithmetic.JointGame.numSt,
    `IU862.Native.Arithmetic.JointGame.numHist,
    `IU862.Native.Arithmetic.JointGame.numWord,
    `IU862.Native.Arithmetic.JointGame.numCredit,
    `IU862.Native.Arithmetic.JointGame.numBest,
    `IU862.Native.Arithmetic.JointGame.numOffer,
    `IU862.Native.Arithmetic.JointGame.strategy_in,
    `IU862.Native.Arithmetic.JointGame.numAnswer,
    `IU862.Native.Arithmetic.JointGame.hist_in,
    `IU862.Native.Arithmetic.JointGame.offer_in,
    `IU862.Native.Arithmetic.JointGame.answer_in,
    `IU862.Native.Arithmetic.JointGame.dGood,
    `IU862.Native.Arithmetic.JointGame.st0,
    `IU862.Native.Arithmetic.JointGame.stS,
    `IU862.Native.Arithmetic.JointGame.hist0,
    `IU862.Native.Arithmetic.JointGame.histS,
    `IU862.Native.Arithmetic.JointGame.wordS,
    `IU862.Native.Arithmetic.JointGame.credit0,
    `IU862.Native.Arithmetic.JointGame.creditS,
    `IU862.Native.Arithmetic.JointGame.hist_exact,
    `IU862.Native.Arithmetic.JointGame.credit_exact,
    `IU862.Native.Arithmetic.JointGame.follows,
    `IU862.Native.Arithmetic.JointGame.word_read,
    `IU862.Native.Arithmetic.JointGame.tapeAt_succ,
    `IU862.Native.Arithmetic.JointGame.good_fields,
    `IU862.Native.Arithmetic.JointGame.word_common_prefix,
    `IU862.Native.Arithmetic.JointGame.legal_play_prefix,
    `IU862.Native.Arithmetic.encodeCredit_read_eq,
    `IU862.Native.Arithmetic.JointGame.replyLegal,
    `IU862.Native.Arithmetic.JointGame.positive_credit,
    `IU862.Native.Arithmetic.JointGame.surplus,
    `IU862.Native.Arithmetic.JointGame.extend,
    `IU862.Native.Arithmetic.JointGame.all_good,
    `IU862.Native.Arithmetic.JointGame.no_two_ii,
    `IU862.Native.Arithmetic.product_tapeMass_bounded,
    `IU862.Native.Arithmetic.compact_inner_from_internal_AD,
    `IU862.Native.Arithmetic.finite_good_word,
    `IU862.Native.Arithmetic.raw_finite_witness,
    `IU862.Native.Arithmetic.outer_null_is_caratheodory,
    `IU862.Native.Arithmetic.outer_null_either_caratheodory,
    `IU862.Native.Arithmetic.countableCutSum_empty,
    `IU862.Native.Arithmetic.outer_null_roster,
    `IU862.Native.Arithmetic.rowsOfTapeEvent_spec,
    `IU862.Native.Arithmetic.rowsOfTapeEvent_sub,
    `IU862.Native.Arithmetic.rowsOfTapeEvent_unflatten,
    `IU862.Native.Arithmetic.flatten_prefix_of_fixed_rows,
    `IU862.Native.Arithmetic.rowsOfTapeEvent_closed,
    `IU862.Native.Arithmetic.rowsOfTapeEvent_projects,
    `IU862.Native.Arithmetic.rowsOfTapeEvent_prefix_projects,
    `IU862.Native.Arithmetic.full_raw_test,
    `IU862.Native.Arithmetic.tensor_full_passes_finite_tests,
    `IU862.Native.Arithmetic.tapePrefixEvent_spec,
    `IU862.Native.Arithmetic.vTapePrefixEvent,
    `IU862.Native.Arithmetic.tapePrefixEvent_sub,
    `IU862.Native.Arithmetic.tapePrefixEvent_pull,
    `IU862.Native.Arithmetic.tensor_full_raw_complement_null,
    `IU862.Native.Arithmetic.badPrefixBank_graph,
    `IU862.Native.Arithmetic.badPrefixBank_read,
    `IU862.Native.Arithmetic.badPrefixBank_maps,
    `IU862.Native.Arithmetic.badPrefixBank_union_null,
    `IU862.Native.Arithmetic.passes_raw_tests_of_not_bad,
    `IU862.Native.Arithmetic.null_union_two,
    `IU862.Native.Arithmetic.positive_outside_two_null,
    `IU862.Native.Arithmetic.degree_null_alternative_of_compact_tests,
    `IU862.Native.Arithmetic.degree_measurable_of_compact_tests,
    `IU862.Native.Arithmetic.degree_zero_one_of_compact_tests,
    `IU862.Native.Arithmetic.tapePrefixEvent_complement,
    `IU862.Native.Arithmetic.actual_initial_law_of_compact_tests,
    `IU862.Native.Arithmetic.actual_prefix_cover_of_compact_tests,
    `IU862.Native.Arithmetic.degree_determination_from_actual_compact_test_producer]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
