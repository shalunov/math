import Lean
import IU862NativeRationalBorelProduct

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Arithmetic.cut_comparable
#print axioms IU862.Native.Arithmetic.scale_zero
#print axioms IU862.Native.Arithmetic.scale_succ
#print axioms IU862.Native.Arithmetic.rationalCut_congr
#print axioms IU862.Native.Arithmetic.dScaleLt
#print axioms IU862.Native.Arithmetic.vScaledCut
#print axioms IU862.Native.Arithmetic.scale_above_one
#print axioms IU862.Native.Arithmetic.cut_not_absorb_positive
#print axioms IU862.Native.Arithmetic.outer_candidate_bounded
#print axioms IU862.Native.Arithmetic.outer_approach_open
#print axioms IU862.Native.Arithmetic.decodeOpen_spec
#print axioms IU862.Native.Arithmetic.vDecodeOpen
#print axioms IU862.Native.Arithmetic.decodeOpen_open
#print axioms IU862.Native.Arithmetic.open_has_code
#print axioms IU862.Native.Arithmetic.vRationalCutRead
#print axioms IU862.Native.Arithmetic.dOpenWitness
#print axioms IU862.Native.Arithmetic.chosenOpenBank_read
#print axioms IU862.Native.Arithmetic.coded_open_approximants
#print axioms IU862.Native.Arithmetic.rem_zero
#print axioms IU862.Native.Arithmetic.rem_den_succ
#print axioms IU862.Native.Arithmetic.rem_split
#print axioms IU862.Native.Arithmetic.rem_cut_split
#print axioms IU862.Native.Arithmetic.numRemDen
#print axioms IU862.Native.Arithmetic.vRemCode
#print axioms IU862.Native.Arithmetic.vRemCut
#print axioms IU862.Native.Arithmetic.slackCodes_read
#print axioms IU862.Native.Arithmetic.outerMassBank_graph
#print axioms IU862.Native.Arithmetic.outerMassBank_read
#print axioms IU862.Native.Arithmetic.outerMassBank_maps
#print axioms IU862.Native.Arithmetic.find_openSlack
#print axioms IU862.Native.Arithmetic.cut_add_rotate
#print axioms IU862.Native.Arithmetic.sumWithResidual
#print axioms IU862.Native.Arithmetic.openSlack_sum_bound
#print axioms IU862.Native.Arithmetic.rosterUnion_spec
#print axioms IU862.Native.Arithmetic.rosterUnion_open
#print axioms IU862.Native.Arithmetic.cut_no_larger
#print axioms IU862.Native.Arithmetic.cut_slack_not_above
#print axioms IU862.Native.Arithmetic.choose_sum_slack
#print axioms IU862.Native.Arithmetic.numerical_outer_countable_subadd
#print axioms IU862.Native.Arithmetic.outerLaw_roster_values
#print axioms IU862.Native.Arithmetic.numerical_outer_measure
#print axioms IU862.Native.Arithmetic.actual_outer_product_measure
#print axioms IU862.Native.Arithmetic.tapeMeet_spec
#print axioms IU862.Native.Arithmetic.vTapeMeet
#print axioms IU862.Native.Arithmetic.vClopenDiff
#print axioms IU862.Native.Arithmetic.outer_cover_binary
#print axioms IU862.Native.Arithmetic.numeric_open_disjoint_add
#print axioms IU862.Native.Arithmetic.meet_open_clopen
#print axioms IU862.Native.Arithmetic.diff_open_clopen
#print axioms IU862.Native.Arithmetic.dCaratheodory
#print axioms IU862.Native.Arithmetic.clopen_caratheodory
#print axioms IU862.Native.Arithmetic.tapeMeet_sub
#print axioms IU862.Native.Arithmetic.tapeDiff_sub
#print axioms IU862.Native.Arithmetic.outerLaw_read
#print axioms IU862.Native.Arithmetic.diff_union
#print axioms IU862.Native.Arithmetic.meet_union_left
#print axioms IU862.Native.Arithmetic.tape_split_union
#print axioms IU862.Native.Arithmetic.outer_split_eq
#print axioms IU862.Native.Arithmetic.carath_complement
#print axioms IU862.Native.Arithmetic.carath_union
#print axioms IU862.Native.Arithmetic.carath_prefix_union
#print axioms IU862.Native.Arithmetic.meetRoster_graph
#print axioms IU862.Native.Arithmetic.meetRoster_read
#print axioms IU862.Native.Arithmetic.meetRoster_maps
#print axioms IU862.Native.Arithmetic.disjoint_prefix_meet
#print axioms IU862.Native.Arithmetic.disjoint_prefix_diff
#print axioms IU862.Native.Arithmetic.finite_outer_partition
#print axioms IU862.Native.Arithmetic.cut_add_countable_upper
#print axioms IU862.Native.Arithmetic.carath_disjoint_roster_union
#print axioms IU862.Native.Arithmetic.disjointize_graph
#print axioms IU862.Native.Arithmetic.disjointize_read
#print axioms IU862.Native.Arithmetic.disjointize_disjoint
#print axioms IU862.Native.Arithmetic.disjointize_union
#print axioms IU862.Native.Arithmetic.carath_roster_union
#print axioms IU862.Native.Arithmetic.outer_additive_on_disjoint_roster
#print axioms IU862.Native.Arithmetic.vRosterUnion
#print axioms IU862.Native.Arithmetic.dModelSigma
#print axioms IU862.Native.Arithmetic.dOpenSigma
#print axioms IU862.Native.Arithmetic.dInBorel
#print axioms IU862.Native.Arithmetic.actualBorel_spec
#print axioms IU862.Native.Arithmetic.actualBorel_open
#print axioms IU862.Native.Arithmetic.actualBorel_sigma
#print axioms IU862.Native.Arithmetic.carathSpace_spec
#print axioms IU862.Native.Arithmetic.carath_actual_sigma
#print axioms IU862.Native.Arithmetic.every_borel_caratheodory
#print axioms IU862.Native.Arithmetic.actualMeasure_graph
#print axioms IU862.Native.Arithmetic.actualMeasure_maps
#print axioms IU862.Native.Arithmetic.actualMeasure_read
#print axioms IU862.Native.Arithmetic.actualMeasure_values
#print axioms IU862.Native.Arithmetic.actual_borel_probability
#print axioms IU862.Native.Arithmetic.actual_borel_probability_clopen
#print axioms IU862.Native.Arithmetic.actual_borel_product_probability

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Arithmetic.cut_comparable,
    `IU862.Native.Arithmetic.scale_zero,
    `IU862.Native.Arithmetic.scale_succ,
    `IU862.Native.Arithmetic.rationalCut_congr,
    `IU862.Native.Arithmetic.dScaleLt,
    `IU862.Native.Arithmetic.vScaledCut,
    `IU862.Native.Arithmetic.scale_above_one,
    `IU862.Native.Arithmetic.cut_not_absorb_positive,
    `IU862.Native.Arithmetic.outer_candidate_bounded,
    `IU862.Native.Arithmetic.outer_approach_open,
    `IU862.Native.Arithmetic.decodeOpen_spec,
    `IU862.Native.Arithmetic.vDecodeOpen,
    `IU862.Native.Arithmetic.decodeOpen_open,
    `IU862.Native.Arithmetic.open_has_code,
    `IU862.Native.Arithmetic.vRationalCutRead,
    `IU862.Native.Arithmetic.dOpenWitness,
    `IU862.Native.Arithmetic.chosenOpenBank_read,
    `IU862.Native.Arithmetic.coded_open_approximants,
    `IU862.Native.Arithmetic.rem_zero,
    `IU862.Native.Arithmetic.rem_den_succ,
    `IU862.Native.Arithmetic.rem_split,
    `IU862.Native.Arithmetic.rem_cut_split,
    `IU862.Native.Arithmetic.numRemDen,
    `IU862.Native.Arithmetic.vRemCode,
    `IU862.Native.Arithmetic.vRemCut,
    `IU862.Native.Arithmetic.slackCodes_read,
    `IU862.Native.Arithmetic.outerMassBank_graph,
    `IU862.Native.Arithmetic.outerMassBank_read,
    `IU862.Native.Arithmetic.outerMassBank_maps,
    `IU862.Native.Arithmetic.find_openSlack,
    `IU862.Native.Arithmetic.cut_add_rotate,
    `IU862.Native.Arithmetic.sumWithResidual,
    `IU862.Native.Arithmetic.openSlack_sum_bound,
    `IU862.Native.Arithmetic.rosterUnion_spec,
    `IU862.Native.Arithmetic.rosterUnion_open,
    `IU862.Native.Arithmetic.cut_no_larger,
    `IU862.Native.Arithmetic.cut_slack_not_above,
    `IU862.Native.Arithmetic.choose_sum_slack,
    `IU862.Native.Arithmetic.numerical_outer_countable_subadd,
    `IU862.Native.Arithmetic.outerLaw_roster_values,
    `IU862.Native.Arithmetic.numerical_outer_measure,
    `IU862.Native.Arithmetic.actual_outer_product_measure,
    `IU862.Native.Arithmetic.tapeMeet_spec,
    `IU862.Native.Arithmetic.vTapeMeet,
    `IU862.Native.Arithmetic.vClopenDiff,
    `IU862.Native.Arithmetic.outer_cover_binary,
    `IU862.Native.Arithmetic.numeric_open_disjoint_add,
    `IU862.Native.Arithmetic.meet_open_clopen,
    `IU862.Native.Arithmetic.diff_open_clopen,
    `IU862.Native.Arithmetic.dCaratheodory,
    `IU862.Native.Arithmetic.clopen_caratheodory,
    `IU862.Native.Arithmetic.tapeMeet_sub,
    `IU862.Native.Arithmetic.tapeDiff_sub,
    `IU862.Native.Arithmetic.outerLaw_read,
    `IU862.Native.Arithmetic.diff_union,
    `IU862.Native.Arithmetic.meet_union_left,
    `IU862.Native.Arithmetic.tape_split_union,
    `IU862.Native.Arithmetic.outer_split_eq,
    `IU862.Native.Arithmetic.carath_complement,
    `IU862.Native.Arithmetic.carath_union,
    `IU862.Native.Arithmetic.carath_prefix_union,
    `IU862.Native.Arithmetic.meetRoster_graph,
    `IU862.Native.Arithmetic.meetRoster_read,
    `IU862.Native.Arithmetic.meetRoster_maps,
    `IU862.Native.Arithmetic.disjoint_prefix_meet,
    `IU862.Native.Arithmetic.disjoint_prefix_diff,
    `IU862.Native.Arithmetic.finite_outer_partition,
    `IU862.Native.Arithmetic.cut_add_countable_upper,
    `IU862.Native.Arithmetic.carath_disjoint_roster_union,
    `IU862.Native.Arithmetic.disjointize_graph,
    `IU862.Native.Arithmetic.disjointize_read,
    `IU862.Native.Arithmetic.disjointize_disjoint,
    `IU862.Native.Arithmetic.disjointize_union,
    `IU862.Native.Arithmetic.carath_roster_union,
    `IU862.Native.Arithmetic.outer_additive_on_disjoint_roster,
    `IU862.Native.Arithmetic.vRosterUnion,
    `IU862.Native.Arithmetic.dModelSigma,
    `IU862.Native.Arithmetic.dOpenSigma,
    `IU862.Native.Arithmetic.dInBorel,
    `IU862.Native.Arithmetic.actualBorel_spec,
    `IU862.Native.Arithmetic.actualBorel_open,
    `IU862.Native.Arithmetic.actualBorel_sigma,
    `IU862.Native.Arithmetic.carathSpace_spec,
    `IU862.Native.Arithmetic.carath_actual_sigma,
    `IU862.Native.Arithmetic.every_borel_caratheodory,
    `IU862.Native.Arithmetic.actualMeasure_graph,
    `IU862.Native.Arithmetic.actualMeasure_maps,
    `IU862.Native.Arithmetic.actualMeasure_read,
    `IU862.Native.Arithmetic.actualMeasure_values,
    `IU862.Native.Arithmetic.actual_borel_probability,
    `IU862.Native.Arithmetic.actual_borel_probability_clopen,
    `IU862.Native.Arithmetic.actual_borel_product_probability]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
