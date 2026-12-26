import Lean
import IU862NativeRationalCreditTree

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Arithmetic.carath_diff
#print axioms IU862.Native.Arithmetic.carath_disjointized
#print axioms IU862.Native.Arithmetic.disjointize_maps
#print axioms IU862.Native.Arithmetic.prefixUnion_sub
#print axioms IU862.Native.Arithmetic.prefixUnion_measure_sum
#print axioms IU862.Native.Arithmetic.numeric_borel_continuity_below
#print axioms IU862.Native.Arithmetic.numeric_product_continuity_below
#print axioms IU862.Native.Arithmetic.cut_add_union_upper
#print axioms IU862.Native.Arithmetic.complementRoster_graph
#print axioms IU862.Native.Arithmetic.complementRoster_read
#print axioms IU862.Native.Arithmetic.complementRoster_maps
#print axioms IU862.Native.Arithmetic.complementRoster_increases
#print axioms IU862.Native.Arithmetic.complementRoster_union
#print axioms IU862.Native.Arithmetic.outer_complement_sum
#print axioms IU862.Native.Arithmetic.complement_measure_sum
#print axioms IU862.Native.Arithmetic.numeric_borel_continuity_above
#print axioms IU862.Native.Arithmetic.numeric_product_continuity_above
#print axioms IU862.Native.Arithmetic.degreeGraph_graph
#print axioms IU862.Native.Arithmetic.degreeGraph_read
#print axioms IU862.Native.Arithmetic.degreeGraph_arrays
#print axioms IU862.Native.Arithmetic.degreeGraph_represents
#print axioms IU862.Native.Arithmetic.vDegreeGraph
#print axioms IU862.Native.Arithmetic.vTapeDegrees
#print axioms IU862.Native.Arithmetic.tapeDegrees_arrays
#print axioms IU862.Native.Arithmetic.tapeDegrees_onto
#print axioms IU862.Native.Arithmetic.degreeGraph_restrict
#print axioms IU862.Native.Arithmetic.degreePullback_spec
#print axioms IU862.Native.Arithmetic.degreePullback_real
#print axioms IU862.Native.Arithmetic.vDegreePullback
#print axioms IU862.Native.Arithmetic.degreePullback_sub
#print axioms IU862.Native.Arithmetic.degreePullback_empty
#print axioms IU862.Native.Arithmetic.degreePullback_full
#print axioms IU862.Native.Arithmetic.degreePullback_mono
#print axioms IU862.Native.Arithmetic.degreePullback_diff
#print axioms IU862.Native.Arithmetic.degreePullback_union
#print axioms IU862.Native.Arithmetic.degreePullback_comp
#print axioms IU862.Native.Arithmetic.degreePullback_reflects_sub
#print axioms IU862.Native.Arithmetic.vProductPush
#print axioms IU862.Native.Arithmetic.degreePushGraph_graph
#print axioms IU862.Native.Arithmetic.degreePushGraph_maps
#print axioms IU862.Native.Arithmetic.degreePushGraph_read
#print axioms IU862.Native.Arithmetic.productPush_mem
#print axioms IU862.Native.Arithmetic.productPush_mono
#print axioms IU862.Native.Arithmetic.productPush_zero
#print axioms IU862.Native.Arithmetic.productPush_one
#print axioms IU862.Native.Arithmetic.actualDegreeFull_spec
#print axioms IU862.Native.Arithmetic.degreeComp_sub
#print axioms IU862.Native.Arithmetic.degree_push_comp_sum
#print axioms IU862.Native.Arithmetic.zero_cut_ne_one
#print axioms IU862.Native.Arithmetic.productPush_full_comp_zero
#print axioms IU862.Native.Arithmetic.productPush_comp_empty_full
#print axioms IU862.Native.Arithmetic.productPush_empty_comp_full
#print axioms IU862.Native.Arithmetic.degree_push_subadd
#print axioms IU862.Native.Arithmetic.full_coded_degree_ultrafilter
#print axioms IU862.Native.Arithmetic.determination_receiver_8_6_1
#print axioms IU862.Native.Arithmetic.vAnnouncedCredit
#print axioms IU862.Native.Arithmetic.announcedCredit_mem
#print axioms IU862.Native.Arithmetic.encodeCredit_ne_zero
#print axioms IU862.Native.Arithmetic.encodeCredit_val
#print axioms IU862.Native.Arithmetic.announcedCredit_code
#print axioms IU862.Native.Arithmetic.announcedCredit_zero
#print axioms IU862.Native.Arithmetic.numPickCredit
#print axioms IU862.Native.Arithmetic.vTapeMassAt
#print axioms IU862.Native.Arithmetic.dEligibleCredit
#print axioms IU862.Native.Arithmetic.dLegalCredit
#print axioms IU862.Native.Arithmetic.dLegalChoice
#print axioms IU862.Native.Arithmetic.legal_credit_exists
#print axioms IU862.Native.Arithmetic.legal_choice_exists
#print axioms IU862.Native.Arithmetic.legal_choice_preserves_capacity
#print axioms IU862.Native.Arithmetic.numAtCredit
#print axioms IU862.Native.Arithmetic.dCreditPlayLegal
#print axioms IU862.Native.Arithmetic.creditPayDef
#print axioms IU862.Native.Arithmetic.credit_game_determined
#print axioms IU862.Native.Arithmetic.dPointLe
#print axioms IU862.Native.Arithmetic.merge_numeric_le
#print axioms IU862.Native.Arithmetic.reduce_numeric_le
#print axioms IU862.Native.Arithmetic.creditLevel_graph
#print axioms IU862.Native.Arithmetic.creditLevel_read
#print axioms IU862.Native.Arithmetic.vCreditLevel
#print axioms IU862.Native.Arithmetic.creditLevel_maps
#print axioms IU862.Native.Arithmetic.creditPoint_conserves
#print axioms IU862.Native.Arithmetic.creditRoot_le_reduced
#print axioms IU862.Native.Arithmetic.credit_le_clopen_level
#print axioms IU862.Native.Arithmetic.credit_closed_lower

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Arithmetic.carath_diff,
    `IU862.Native.Arithmetic.carath_disjointized,
    `IU862.Native.Arithmetic.disjointize_maps,
    `IU862.Native.Arithmetic.prefixUnion_sub,
    `IU862.Native.Arithmetic.prefixUnion_measure_sum,
    `IU862.Native.Arithmetic.numeric_borel_continuity_below,
    `IU862.Native.Arithmetic.numeric_product_continuity_below,
    `IU862.Native.Arithmetic.cut_add_union_upper,
    `IU862.Native.Arithmetic.complementRoster_graph,
    `IU862.Native.Arithmetic.complementRoster_read,
    `IU862.Native.Arithmetic.complementRoster_maps,
    `IU862.Native.Arithmetic.complementRoster_increases,
    `IU862.Native.Arithmetic.complementRoster_union,
    `IU862.Native.Arithmetic.outer_complement_sum,
    `IU862.Native.Arithmetic.complement_measure_sum,
    `IU862.Native.Arithmetic.numeric_borel_continuity_above,
    `IU862.Native.Arithmetic.numeric_product_continuity_above,
    `IU862.Native.Arithmetic.degreeGraph_graph,
    `IU862.Native.Arithmetic.degreeGraph_read,
    `IU862.Native.Arithmetic.degreeGraph_arrays,
    `IU862.Native.Arithmetic.degreeGraph_represents,
    `IU862.Native.Arithmetic.vDegreeGraph,
    `IU862.Native.Arithmetic.vTapeDegrees,
    `IU862.Native.Arithmetic.tapeDegrees_arrays,
    `IU862.Native.Arithmetic.tapeDegrees_onto,
    `IU862.Native.Arithmetic.degreeGraph_restrict,
    `IU862.Native.Arithmetic.degreePullback_spec,
    `IU862.Native.Arithmetic.degreePullback_real,
    `IU862.Native.Arithmetic.vDegreePullback,
    `IU862.Native.Arithmetic.degreePullback_sub,
    `IU862.Native.Arithmetic.degreePullback_empty,
    `IU862.Native.Arithmetic.degreePullback_full,
    `IU862.Native.Arithmetic.degreePullback_mono,
    `IU862.Native.Arithmetic.degreePullback_diff,
    `IU862.Native.Arithmetic.degreePullback_union,
    `IU862.Native.Arithmetic.degreePullback_comp,
    `IU862.Native.Arithmetic.degreePullback_reflects_sub,
    `IU862.Native.Arithmetic.vProductPush,
    `IU862.Native.Arithmetic.degreePushGraph_graph,
    `IU862.Native.Arithmetic.degreePushGraph_maps,
    `IU862.Native.Arithmetic.degreePushGraph_read,
    `IU862.Native.Arithmetic.productPush_mem,
    `IU862.Native.Arithmetic.productPush_mono,
    `IU862.Native.Arithmetic.productPush_zero,
    `IU862.Native.Arithmetic.productPush_one,
    `IU862.Native.Arithmetic.actualDegreeFull_spec,
    `IU862.Native.Arithmetic.degreeComp_sub,
    `IU862.Native.Arithmetic.degree_push_comp_sum,
    `IU862.Native.Arithmetic.zero_cut_ne_one,
    `IU862.Native.Arithmetic.productPush_full_comp_zero,
    `IU862.Native.Arithmetic.productPush_comp_empty_full,
    `IU862.Native.Arithmetic.productPush_empty_comp_full,
    `IU862.Native.Arithmetic.degree_push_subadd,
    `IU862.Native.Arithmetic.full_coded_degree_ultrafilter,
    `IU862.Native.Arithmetic.determination_receiver_8_6_1,
    `IU862.Native.Arithmetic.vAnnouncedCredit,
    `IU862.Native.Arithmetic.announcedCredit_mem,
    `IU862.Native.Arithmetic.encodeCredit_ne_zero,
    `IU862.Native.Arithmetic.encodeCredit_val,
    `IU862.Native.Arithmetic.announcedCredit_code,
    `IU862.Native.Arithmetic.announcedCredit_zero,
    `IU862.Native.Arithmetic.numPickCredit,
    `IU862.Native.Arithmetic.vTapeMassAt,
    `IU862.Native.Arithmetic.dEligibleCredit,
    `IU862.Native.Arithmetic.dLegalCredit,
    `IU862.Native.Arithmetic.dLegalChoice,
    `IU862.Native.Arithmetic.legal_credit_exists,
    `IU862.Native.Arithmetic.legal_choice_exists,
    `IU862.Native.Arithmetic.legal_choice_preserves_capacity,
    `IU862.Native.Arithmetic.numAtCredit,
    `IU862.Native.Arithmetic.dCreditPlayLegal,
    `IU862.Native.Arithmetic.creditPayDef,
    `IU862.Native.Arithmetic.credit_game_determined,
    `IU862.Native.Arithmetic.dPointLe,
    `IU862.Native.Arithmetic.merge_numeric_le,
    `IU862.Native.Arithmetic.reduce_numeric_le,
    `IU862.Native.Arithmetic.creditLevel_graph,
    `IU862.Native.Arithmetic.creditLevel_read,
    `IU862.Native.Arithmetic.vCreditLevel,
    `IU862.Native.Arithmetic.creditLevel_maps,
    `IU862.Native.Arithmetic.creditPoint_conserves,
    `IU862.Native.Arithmetic.creditRoot_le_reduced,
    `IU862.Native.Arithmetic.credit_le_clopen_level,
    `IU862.Native.Arithmetic.credit_closed_lower]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
