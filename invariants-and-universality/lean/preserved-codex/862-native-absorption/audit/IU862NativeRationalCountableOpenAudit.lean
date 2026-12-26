import Lean
import IU862NativeRationalCountableOpen

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Arithmetic.numTimes
#print axioms IU862.Native.Arithmetic.step_times
#print axioms IU862.Native.Arithmetic.mul_zero
#print axioms IU862.Native.Arithmetic.mul_succ
#print axioms IU862.Native.Arithmetic.zero_mul
#print axioms IU862.Native.Arithmetic.mul_one
#print axioms IU862.Native.Arithmetic.add_assoc
#print axioms IU862.Native.Arithmetic.add_left_comm
#print axioms IU862.Native.Arithmetic.succ_mul
#print axioms IU862.Native.Arithmetic.mul_comm
#print axioms IU862.Native.Arithmetic.one_mul
#print axioms IU862.Native.Arithmetic.mul_add
#print axioms IU862.Native.Arithmetic.add_mul
#print axioms IU862.Native.Arithmetic.mul_assoc
#print axioms IU862.Native.Arithmetic.mul_left_comm
#print axioms IU862.Native.Arithmetic.add_strict_left
#print axioms IU862.Native.Arithmetic.mul_strict_of_pos_left
#print axioms IU862.Native.Arithmetic.mul_strict_of_pos_right
#print axioms IU862.Native.Arithmetic.mul_pos
#print axioms IU862.Native.Arithmetic.mul_lt_cancel_left
#print axioms IU862.Native.Arithmetic.mul_lt_cancel_right
#print axioms IU862.Native.Arithmetic.mul_eq_cancel_right
#print axioms IU862.Native.Arithmetic.add_pos_left
#print axioms IU862.Native.Arithmetic.add_pos_right
#print axioms IU862.Native.Arithmetic.qEq_refl
#print axioms IU862.Native.Arithmetic.qEq_symm
#print axioms IU862.Native.Arithmetic.qLt_irrefl
#print axioms IU862.Native.Arithmetic.qLt_trans
#print axioms IU862.Native.Arithmetic.qEq_lt_left
#print axioms IU862.Native.Arithmetic.qEq_lt_right
#print axioms IU862.Native.Arithmetic.qEq_trans
#print axioms IU862.Native.Arithmetic.q_trichotomy
#print axioms IU862.Native.Arithmetic.q_dense
#print axioms IU862.Native.Arithmetic.q_add_comm
#print axioms IU862.Native.Arithmetic.q_add_assoc
#print axioms IU862.Native.Arithmetic.q_mul_comm
#print axioms IU862.Native.Arithmetic.q_mul_assoc
#print axioms IU862.Native.Arithmetic.q_mul_one
#print axioms IU862.Native.Arithmetic.q_mul_div_cancel
#print axioms IU862.Native.Arithmetic.q_div_mul_cancel
#print axioms IU862.Native.Arithmetic.q_mul_lt_right
#print axioms IU862.Native.Arithmetic.q_mul_lt_left
#print axioms IU862.Native.Arithmetic.q_div_lt_iff
#print axioms IU862.Native.Arithmetic.q_lt_div_iff
#print axioms IU862.Native.Arithmetic.q_add_lt_right
#print axioms IU862.Native.Arithmetic.q_add_lt_left
#print axioms IU862.Native.Arithmetic.q_lt_add_left
#print axioms IU862.Native.Arithmetic.q_lt_add_right
#print axioms IU862.Native.Arithmetic.q_mul_add
#print axioms IU862.Native.Arithmetic.dRatLive
#print axioms IU862.Native.Arithmetic.positiveQ_spec
#print axioms IU862.Native.Arithmetic.numQReadNum
#print axioms IU862.Native.Arithmetic.numQReadDen
#print axioms IU862.Native.Arithmetic.qCode_mem
#print axioms IU862.Native.Arithmetic.qRead_code
#print axioms IU862.Native.Arithmetic.qCode_read
#print axioms IU862.Native.Arithmetic.dObjQLt
#print axioms IU862.Native.Arithmetic.fractionOrder_spec
#print axioms IU862.Native.Arithmetic.fractionOrder_cmp
#print axioms IU862.Native.Arithmetic.fractionOrder_cmp_read
#print axioms IU862.Native.Arithmetic.fractionOrder_dense
#print axioms IU862.Native.Arithmetic.numerical_cut_spec
#print axioms IU862.Native.Arithmetic.numerical_cut_ext
#print axioms IU862.Native.Arithmetic.numerical_cut_down
#print axioms IU862.Native.Arithmetic.numerical_cut_round
#print axioms IU862.Native.Arithmetic.numerical_cut_congr
#print axioms IU862.Native.Arithmetic.numerical_zero
#print axioms IU862.Native.Arithmetic.rationalCut_spec
#print axioms IU862.Native.Arithmetic.rationalCut_has
#print axioms IU862.Native.Arithmetic.rationalCut_mem
#print axioms IU862.Native.Arithmetic.cutOne_mem
#print axioms IU862.Native.Arithmetic.dQOpLt
#print axioms IU862.Native.Arithmetic.dSpread
#print axioms IU862.Native.Arithmetic.dCutOpTest
#print axioms IU862.Native.Arithmetic.cutOp_spec
#print axioms IU862.Native.Arithmetic.vCutOp
#print axioms IU862.Native.Arithmetic.cutOp_has
#print axioms IU862.Native.Arithmetic.cutAdd_has
#print axioms IU862.Native.Arithmetic.cutMul_has
#print axioms IU862.Native.Arithmetic.cutOp_mem
#print axioms IU862.Native.Arithmetic.cutAdd_mem
#print axioms IU862.Native.Arithmetic.cutMul_mem
#print axioms IU862.Native.Arithmetic.cut_add_zero
#print axioms IU862.Native.Arithmetic.cut_op_comm
#print axioms IU862.Native.Arithmetic.cut_mul_zero
#print axioms IU862.Native.Arithmetic.cut_mul_one
#print axioms IU862.Native.Arithmetic.cut_add_increasing
#print axioms IU862.Native.Arithmetic.cut_add_mono
#print axioms IU862.Native.Arithmetic.add_cut_exact
#print axioms IU862.Native.Arithmetic.q_sub_add
#print axioms IU862.Native.Arithmetic.q_half_lt
#print axioms IU862.Native.Arithmetic.q_add_left_rounded
#print axioms IU862.Native.Arithmetic.q_add_right_rounded
#print axioms IU862.Native.Arithmetic.q_mul_left_rounded
#print axioms IU862.Native.Arithmetic.q_mul_right_rounded
#print axioms IU862.Native.Arithmetic.cut_add_rational
#print axioms IU862.Native.Arithmetic.cut_mul_rational
#print axioms IU862.Native.Arithmetic.cutAdd_comm
#print axioms IU862.Native.Arithmetic.cutMul_comm
#print axioms IU862.Native.Arithmetic.cut_add_assoc_sub
#print axioms IU862.Native.Arithmetic.cut_add_assoc
#print axioms IU862.Native.Arithmetic.cut_mul_assoc_sub
#print axioms IU862.Native.Arithmetic.cut_mul_assoc
#print axioms IU862.Native.Arithmetic.cut_common_upper
#print axioms IU862.Native.Arithmetic.rational_product_sub
#print axioms IU862.Native.Arithmetic.cut_left_distrib
#print axioms IU862.Native.Arithmetic.cutOperator_graph
#print axioms IU862.Native.Arithmetic.cutOperator_maps
#print axioms IU862.Native.Arithmetic.cutOperator_read
#print axioms IU862.Native.Arithmetic.numerical_additive
#print axioms IU862.Native.Arithmetic.numerical_product
#print axioms IU862.Native.Arithmetic.numeric_product_weights
#print axioms IU862.Native.Arithmetic.numeric_product_content
#print axioms IU862.Native.Arithmetic.clopenDiff_spec
#print axioms IU862.Native.Arithmetic.clopenDiff_clopen
#print axioms IU862.Native.Arithmetic.numeric_content_mono
#print axioms IU862.Native.Arithmetic.numeric_open_mem
#print axioms IU862.Native.Arithmetic.open_content_has
#print axioms IU862.Native.Arithmetic.openTile_mono
#print axioms IU862.Native.Arithmetic.numeric_open_mono
#print axioms IU862.Native.Arithmetic.openTile_exact
#print axioms IU862.Native.Arithmetic.numeric_open_clopen
#print axioms IU862.Native.Arithmetic.dModelOpen
#print axioms IU862.Native.Arithmetic.dOpenContentHas
#print axioms IU862.Native.Arithmetic.dOuterTest
#print axioms IU862.Native.Arithmetic.outer_spec
#print axioms IU862.Native.Arithmetic.vOuterCandidate
#print axioms IU862.Native.Arithmetic.outer_candidate_mem
#print axioms IU862.Native.Arithmetic.outer_directed_lower
#print axioms IU862.Native.Arithmetic.outer_directed_greatest
#print axioms IU862.Native.Arithmetic.outer_candidate_mono
#print axioms IU862.Native.Arithmetic.outer_agrees_open
#print axioms IU862.Native.Arithmetic.outer_agrees_clopen
#print axioms IU862.Native.Arithmetic.outerLaw_graph
#print axioms IU862.Native.Arithmetic.outerLaw_maps
#print axioms IU862.Native.Arithmetic.numerical_outer_extends
#print axioms IU862.Native.Arithmetic.vNumericOpenMass
#print axioms IU862.Native.Arithmetic.openMassBank_graph
#print axioms IU862.Native.Arithmetic.openMassBank_read
#print axioms IU862.Native.Arithmetic.numeric_open_continuous_below
#print axioms IU862.Native.Arithmetic.numeric_open_directed_sup
#print axioms IU862.Native.Arithmetic.tapeUnion_spec
#print axioms IU862.Native.Arithmetic.vTapeUnion
#print axioms IU862.Native.Arithmetic.tapeUnion_mono
#print axioms IU862.Native.Arithmetic.tapeUnion_open
#print axioms IU862.Native.Arithmetic.tapeUnion_clopen
#print axioms IU862.Native.Arithmetic.numeric_clopen_subadd
#print axioms IU862.Native.Arithmetic.twinOpenTiles_read
#print axioms IU862.Native.Arithmetic.numeric_open_subadd
#print axioms IU862.Native.Arithmetic.cutProjection_graph
#print axioms IU862.Native.Arithmetic.cutProjection_maps
#print axioms IU862.Native.Arithmetic.cutProjection_read
#print axioms IU862.Native.Arithmetic.cut_additive_fold
#print axioms IU862.Native.Arithmetic.vSumTo
#print axioms IU862.Native.Arithmetic.sumTo_mem
#print axioms IU862.Native.Arithmetic.sumTo_zero
#print axioms IU862.Native.Arithmetic.sumTo_succ
#print axioms IU862.Native.Arithmetic.sumBank_graph
#print axioms IU862.Native.Arithmetic.sumBank_read
#print axioms IU862.Native.Arithmetic.countableCutSum_mem
#print axioms IU862.Native.Arithmetic.countableCutSum_has
#print axioms IU862.Native.Arithmetic.openMassBank_maps
#print axioms IU862.Native.Arithmetic.prefixUnion_open
#print axioms IU862.Native.Arithmetic.prefixUnion_open_bound
#print axioms IU862.Native.Arithmetic.numerical_open_countable_subadd

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Arithmetic.numTimes,
    `IU862.Native.Arithmetic.step_times,
    `IU862.Native.Arithmetic.mul_zero,
    `IU862.Native.Arithmetic.mul_succ,
    `IU862.Native.Arithmetic.zero_mul,
    `IU862.Native.Arithmetic.mul_one,
    `IU862.Native.Arithmetic.add_assoc,
    `IU862.Native.Arithmetic.add_left_comm,
    `IU862.Native.Arithmetic.succ_mul,
    `IU862.Native.Arithmetic.mul_comm,
    `IU862.Native.Arithmetic.one_mul,
    `IU862.Native.Arithmetic.mul_add,
    `IU862.Native.Arithmetic.add_mul,
    `IU862.Native.Arithmetic.mul_assoc,
    `IU862.Native.Arithmetic.mul_left_comm,
    `IU862.Native.Arithmetic.add_strict_left,
    `IU862.Native.Arithmetic.mul_strict_of_pos_left,
    `IU862.Native.Arithmetic.mul_strict_of_pos_right,
    `IU862.Native.Arithmetic.mul_pos,
    `IU862.Native.Arithmetic.mul_lt_cancel_left,
    `IU862.Native.Arithmetic.mul_lt_cancel_right,
    `IU862.Native.Arithmetic.mul_eq_cancel_right,
    `IU862.Native.Arithmetic.add_pos_left,
    `IU862.Native.Arithmetic.add_pos_right,
    `IU862.Native.Arithmetic.qEq_refl,
    `IU862.Native.Arithmetic.qEq_symm,
    `IU862.Native.Arithmetic.qLt_irrefl,
    `IU862.Native.Arithmetic.qLt_trans,
    `IU862.Native.Arithmetic.qEq_lt_left,
    `IU862.Native.Arithmetic.qEq_lt_right,
    `IU862.Native.Arithmetic.qEq_trans,
    `IU862.Native.Arithmetic.q_trichotomy,
    `IU862.Native.Arithmetic.q_dense,
    `IU862.Native.Arithmetic.q_add_comm,
    `IU862.Native.Arithmetic.q_add_assoc,
    `IU862.Native.Arithmetic.q_mul_comm,
    `IU862.Native.Arithmetic.q_mul_assoc,
    `IU862.Native.Arithmetic.q_mul_one,
    `IU862.Native.Arithmetic.q_mul_div_cancel,
    `IU862.Native.Arithmetic.q_div_mul_cancel,
    `IU862.Native.Arithmetic.q_mul_lt_right,
    `IU862.Native.Arithmetic.q_mul_lt_left,
    `IU862.Native.Arithmetic.q_div_lt_iff,
    `IU862.Native.Arithmetic.q_lt_div_iff,
    `IU862.Native.Arithmetic.q_add_lt_right,
    `IU862.Native.Arithmetic.q_add_lt_left,
    `IU862.Native.Arithmetic.q_lt_add_left,
    `IU862.Native.Arithmetic.q_lt_add_right,
    `IU862.Native.Arithmetic.q_mul_add,
    `IU862.Native.Arithmetic.dRatLive,
    `IU862.Native.Arithmetic.positiveQ_spec,
    `IU862.Native.Arithmetic.numQReadNum,
    `IU862.Native.Arithmetic.numQReadDen,
    `IU862.Native.Arithmetic.qCode_mem,
    `IU862.Native.Arithmetic.qRead_code,
    `IU862.Native.Arithmetic.qCode_read,
    `IU862.Native.Arithmetic.dObjQLt,
    `IU862.Native.Arithmetic.fractionOrder_spec,
    `IU862.Native.Arithmetic.fractionOrder_cmp,
    `IU862.Native.Arithmetic.fractionOrder_cmp_read,
    `IU862.Native.Arithmetic.fractionOrder_dense,
    `IU862.Native.Arithmetic.numerical_cut_spec,
    `IU862.Native.Arithmetic.numerical_cut_ext,
    `IU862.Native.Arithmetic.numerical_cut_down,
    `IU862.Native.Arithmetic.numerical_cut_round,
    `IU862.Native.Arithmetic.numerical_cut_congr,
    `IU862.Native.Arithmetic.numerical_zero,
    `IU862.Native.Arithmetic.rationalCut_spec,
    `IU862.Native.Arithmetic.rationalCut_has,
    `IU862.Native.Arithmetic.rationalCut_mem,
    `IU862.Native.Arithmetic.cutOne_mem,
    `IU862.Native.Arithmetic.dQOpLt,
    `IU862.Native.Arithmetic.dSpread,
    `IU862.Native.Arithmetic.dCutOpTest,
    `IU862.Native.Arithmetic.cutOp_spec,
    `IU862.Native.Arithmetic.vCutOp,
    `IU862.Native.Arithmetic.cutOp_has,
    `IU862.Native.Arithmetic.cutAdd_has,
    `IU862.Native.Arithmetic.cutMul_has,
    `IU862.Native.Arithmetic.cutOp_mem,
    `IU862.Native.Arithmetic.cutAdd_mem,
    `IU862.Native.Arithmetic.cutMul_mem,
    `IU862.Native.Arithmetic.cut_add_zero,
    `IU862.Native.Arithmetic.cut_op_comm,
    `IU862.Native.Arithmetic.cut_mul_zero,
    `IU862.Native.Arithmetic.cut_mul_one,
    `IU862.Native.Arithmetic.cut_add_increasing,
    `IU862.Native.Arithmetic.cut_add_mono,
    `IU862.Native.Arithmetic.add_cut_exact,
    `IU862.Native.Arithmetic.q_sub_add,
    `IU862.Native.Arithmetic.q_half_lt,
    `IU862.Native.Arithmetic.q_add_left_rounded,
    `IU862.Native.Arithmetic.q_add_right_rounded,
    `IU862.Native.Arithmetic.q_mul_left_rounded,
    `IU862.Native.Arithmetic.q_mul_right_rounded,
    `IU862.Native.Arithmetic.cut_add_rational,
    `IU862.Native.Arithmetic.cut_mul_rational,
    `IU862.Native.Arithmetic.cutAdd_comm,
    `IU862.Native.Arithmetic.cutMul_comm,
    `IU862.Native.Arithmetic.cut_add_assoc_sub,
    `IU862.Native.Arithmetic.cut_add_assoc,
    `IU862.Native.Arithmetic.cut_mul_assoc_sub,
    `IU862.Native.Arithmetic.cut_mul_assoc,
    `IU862.Native.Arithmetic.cut_common_upper,
    `IU862.Native.Arithmetic.rational_product_sub,
    `IU862.Native.Arithmetic.cut_left_distrib,
    `IU862.Native.Arithmetic.cutOperator_graph,
    `IU862.Native.Arithmetic.cutOperator_maps,
    `IU862.Native.Arithmetic.cutOperator_read,
    `IU862.Native.Arithmetic.numerical_additive,
    `IU862.Native.Arithmetic.numerical_product,
    `IU862.Native.Arithmetic.numeric_product_weights,
    `IU862.Native.Arithmetic.numeric_product_content,
    `IU862.Native.Arithmetic.clopenDiff_spec,
    `IU862.Native.Arithmetic.clopenDiff_clopen,
    `IU862.Native.Arithmetic.numeric_content_mono,
    `IU862.Native.Arithmetic.numeric_open_mem,
    `IU862.Native.Arithmetic.open_content_has,
    `IU862.Native.Arithmetic.openTile_mono,
    `IU862.Native.Arithmetic.numeric_open_mono,
    `IU862.Native.Arithmetic.openTile_exact,
    `IU862.Native.Arithmetic.numeric_open_clopen,
    `IU862.Native.Arithmetic.dModelOpen,
    `IU862.Native.Arithmetic.dOpenContentHas,
    `IU862.Native.Arithmetic.dOuterTest,
    `IU862.Native.Arithmetic.outer_spec,
    `IU862.Native.Arithmetic.vOuterCandidate,
    `IU862.Native.Arithmetic.outer_candidate_mem,
    `IU862.Native.Arithmetic.outer_directed_lower,
    `IU862.Native.Arithmetic.outer_directed_greatest,
    `IU862.Native.Arithmetic.outer_candidate_mono,
    `IU862.Native.Arithmetic.outer_agrees_open,
    `IU862.Native.Arithmetic.outer_agrees_clopen,
    `IU862.Native.Arithmetic.outerLaw_graph,
    `IU862.Native.Arithmetic.outerLaw_maps,
    `IU862.Native.Arithmetic.numerical_outer_extends,
    `IU862.Native.Arithmetic.vNumericOpenMass,
    `IU862.Native.Arithmetic.openMassBank_graph,
    `IU862.Native.Arithmetic.openMassBank_read,
    `IU862.Native.Arithmetic.numeric_open_continuous_below,
    `IU862.Native.Arithmetic.numeric_open_directed_sup,
    `IU862.Native.Arithmetic.tapeUnion_spec,
    `IU862.Native.Arithmetic.vTapeUnion,
    `IU862.Native.Arithmetic.tapeUnion_mono,
    `IU862.Native.Arithmetic.tapeUnion_open,
    `IU862.Native.Arithmetic.tapeUnion_clopen,
    `IU862.Native.Arithmetic.numeric_clopen_subadd,
    `IU862.Native.Arithmetic.twinOpenTiles_read,
    `IU862.Native.Arithmetic.numeric_open_subadd,
    `IU862.Native.Arithmetic.cutProjection_graph,
    `IU862.Native.Arithmetic.cutProjection_maps,
    `IU862.Native.Arithmetic.cutProjection_read,
    `IU862.Native.Arithmetic.cut_additive_fold,
    `IU862.Native.Arithmetic.vSumTo,
    `IU862.Native.Arithmetic.sumTo_mem,
    `IU862.Native.Arithmetic.sumTo_zero,
    `IU862.Native.Arithmetic.sumTo_succ,
    `IU862.Native.Arithmetic.sumBank_graph,
    `IU862.Native.Arithmetic.sumBank_read,
    `IU862.Native.Arithmetic.countableCutSum_mem,
    `IU862.Native.Arithmetic.countableCutSum_has,
    `IU862.Native.Arithmetic.openMassBank_maps,
    `IU862.Native.Arithmetic.prefixUnion_open,
    `IU862.Native.Arithmetic.prefixUnion_open_bound,
    `IU862.Native.Arithmetic.numerical_open_countable_subadd]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
