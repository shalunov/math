import Lean
import IU861NativePrinted

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Arithmetic.shiftLawBank_graph
#print axioms IU862.Native.Arithmetic.shiftLawBank_read
#print axioms IU862.Native.Arithmetic.vShiftLawBank
#print axioms IU862.Native.Arithmetic.shiftLawBank_zero
#print axioms IU862.Native.Arithmetic.shifted_row_probabilities
#print axioms IU862.Native.Arithmetic.vRowWeightsParam
#print axioms IU862.Native.Arithmetic.vPrefixWeightParam
#print axioms IU862.Native.Arithmetic.vProductWeight
#print axioms IU862.Native.Arithmetic.vMarkedParam
#print axioms IU862.Native.Arithmetic.vClopenMassParam
#print axioms IU862.Native.Arithmetic.vProductClopen
#print axioms IU862.Native.Arithmetic.rawTailLaw_graph
#print axioms IU862.Native.Arithmetic.vRawTailLaw
#print axioms IU862.Native.Arithmetic.tailMeasureBank_graph
#print axioms IU862.Native.Arithmetic.tailMeasureBank_read
#print axioms IU862.Native.Arithmetic.tapeImage_rowsOfTapeEvent
#print axioms IU862.Native.Arithmetic.tailMeasureBank_root
#print axioms IU862.Native.Arithmetic.tailMeasureBank_empty
#print axioms IU862.Native.Arithmetic.raw_local_full_of_tail_extensions
#print axioms IU862.Native.Arithmetic.compact_producer_of_actual_tail_extensions
#print axioms IU862.Native.Arithmetic.degree_determination_from_actual_tail_extensions
#print axioms IU862.Native.Arithmetic.sections_raw_sub
#print axioms IU862.Native.Arithmetic.tapeImage_sub
#print axioms IU862.Native.Arithmetic.section_of_closed_tape_open_complement
#print axioms IU862.Native.Arithmetic.section_of_closed_tape_borel
#print axioms IU862.Native.Arithmetic.rowsOfClosedTape_gridHull
#print axioms IU862.Native.Arithmetic.closedTape_sectionBank_intersection
#print axioms IU862.Native.Arithmetic.tail_closedSection_is_inf
#print axioms IU862.Native.Arithmetic.twoRoster_graph
#print axioms IU862.Native.Arithmetic.twoRoster_read
#print axioms IU862.Native.Arithmetic.borel_empty
#print axioms IU862.Native.Arithmetic.twoRoster_borel
#print axioms IU862.Native.Arithmetic.twoRoster_union
#print axioms IU862.Native.Arithmetic.twoRoster_disjoint
#print axioms IU862.Native.Arithmetic.borel_union_two
#print axioms IU862.Native.Arithmetic.borel_diff_two
#print axioms IU862.Native.Arithmetic.probability_add_two
#print axioms IU862.Native.Arithmetic.probability_mono
#print axioms IU862.Native.Arithmetic.probability_complement_sum
#print axioms IU862.Native.Arithmetic.prefixUnion_borel
#print axioms IU862.Native.Arithmetic.disjointize_borel
#print axioms IU862.Native.Arithmetic.probability_values_maps
#print axioms IU862.Native.Arithmetic.probability_prefix_sum
#print axioms IU862.Native.Arithmetic.probability_continuity_below
#print axioms IU862.Native.Arithmetic.probability_cut_bounded
#print axioms IU862.Native.Arithmetic.probability_continuity_above
#print axioms IU862.Native.Arithmetic.dDegreeImageOfTape
#print axioms IU862.Native.Arithmetic.rational_cut_below_positive
#print axioms IU862.Native.Arithmetic.represented_row_positive_degree_image
#print axioms IU862.Native.Arithmetic.read_off_graph
#print axioms IU862.Native.Arithmetic.append_raw_mem
#print axioms IU862.Native.Arithmetic.append_grid_of_bits
#print axioms IU862.Native.Arithmetic.vCellMass
#print axioms IU862.Native.Arithmetic.cellMass_local
#print axioms IU862.Native.Arithmetic.cellMass_cut
#print axioms IU862.Native.Arithmetic.cellMass_decreases
#print axioms IU862.Native.Arithmetic.highCells_spec
#print axioms IU862.Native.Arithmetic.vHighCells
#print axioms IU862.Native.Arithmetic.highCells_clopen
#print axioms IU862.Native.Arithmetic.highBank_graph
#print axioms IU862.Native.Arithmetic.highBank_read
#print axioms IU862.Native.Arithmetic.highBank_maps
#print axioms IU862.Native.Arithmetic.highBank_decreases
#print axioms IU862.Native.Arithmetic.highLimit_spec
#print axioms IU862.Native.Arithmetic.highLimit_borel
#print axioms IU862.Native.Arithmetic.highLimit_positive
#print axioms IU862.Native.Arithmetic.highLimit_good_child
#print axioms IU862.Native.Arithmetic.genuine_rows_projective
#print axioms IU862.Native.Arithmetic.q_quarter_pair_lt
#print axioms IU862.Native.Arithmetic.tail_positive_extensions_of_grid_estimate
#print axioms IU862.Native.Arithmetic.degree_determination_from_actual_grid_estimate
#print axioms IU862.Native.Arithmetic.shiftLawBank_step
#print axioms IU862.Native.Arithmetic.shiftLawBank_at_zero
#print axioms IU862.Native.Arithmetic.headHigh_spec
#print axioms IU862.Native.Arithmetic.headHigh_same_actual_cells
#print axioms IU862.Native.Arithmetic.grid_estimate_of_finite_head_bound
#print axioms IU862.Native.Arithmetic.degree_determination_from_finite_head_bound
#print axioms IU862.Native.Arithmetic.numFirstRowAddr
#print axioms IU862.Native.Arithmetic.numTailRowAddr
#print axioms IU862.Native.Arithmetic.firstRowAddr_strict
#print axioms IU862.Native.Arithmetic.firstRowAddr_ge
#print axioms IU862.Native.Arithmetic.inserted_cp_add
#print axioms IU862.Native.Arithmetic.tailRowAddr_formula
#print axioms IU862.Native.Arithmetic.tailRowAddr_ge
#print axioms IU862.Native.Arithmetic.tailRowAddr_strict
#print axioms IU862.Native.Arithmetic.numAddrPrefixCut
#print axioms IU862.Native.Arithmetic.addrPrefixCut_spec
#print axioms IU862.Native.Arithmetic.headAddr_inside
#print axioms IU862.Native.Arithmetic.tailAddr_inside
#print axioms IU862.Native.Arithmetic.headDepth_spec
#print axioms IU862.Native.Arithmetic.tailDepth_spec
#print axioms IU862.Native.Arithmetic.firstRowTape_bits
#print axioms IU862.Native.Arithmetic.tailRowTape_bits
#print axioms IU862.Native.Arithmetic.tape_prefix_exact_head_tail
#print axioms IU862.Native.Arithmetic.fnHeadTailInterleave
#print axioms IU862.Native.Arithmetic.interleave_bits
#print axioms IU862.Native.Arithmetic.firstRowInterleave
#print axioms IU862.Native.Arithmetic.tailRowInterleave
#print axioms IU862.Native.Arithmetic.tape_exact_rectangle
#print axioms IU862.Native.Arithmetic.headTail_depth_widen
#print axioms IU862.Native.Arithmetic.head_row_event_literal
#print axioms IU862.Native.Arithmetic.tail_row_event_literal
#print axioms IU862.Native.Arithmetic.shiftedLawBank_one
#print axioms IU862.Native.Arithmetic.tailDepth_at_succ
#print axioms IU862.Native.Arithmetic.fold_pad_units
#print axioms IU862.Native.Arithmetic.tail_factor_is_actual_prefix
#print axioms IU862.Native.Arithmetic.prefixWeight_actual_head_tail_cylinder
#print axioms IU862.Native.Arithmetic.measured_tape_cylinder_head_tail
#print axioms IU862.Native.Arithmetic.rvTapeCylinder
#print axioms IU862.Native.Arithmetic.dWordLevel
#print axioms IU862.Native.Arithmetic.wordCylinder_unique
#print axioms IU862.Native.Arithmetic.vLabelCylinder
#print axioms IU862.Native.Arithmetic.labelRoster_graph
#print axioms IU862.Native.Arithmetic.labelRoster_read
#print axioms IU862.Native.Arithmetic.labelCylinder_clopen
#print axioms IU862.Native.Arithmetic.labelRoster_borel
#print axioms IU862.Native.Arithmetic.labelRoster_disjoint
#print axioms IU862.Native.Arithmetic.labelRoster_union
#print axioms IU862.Native.Arithmetic.labelRoster_probability
#print axioms IU862.Native.Arithmetic.unflatten_read_at
#print axioms IU862.Native.Arithmetic.row_succ_interleave
#print axioms IU862.Native.Arithmetic.append_first
#print axioms IU862.Native.Arithmetic.splice_one_interleave
#print axioms IU862.Native.Arithmetic.headTail_eta
#print axioms IU862.Native.Arithmetic.vPhysicalSection
#print axioms IU862.Native.Arithmetic.physicalSection_iff
#print axioms IU862.Native.Arithmetic.empty_raw_prefix
#print axioms IU862.Native.Arithmetic.physicalSection_same_head
#print axioms IU862.Native.Arithmetic.physicalSection_clopen
#print axioms IU862.Native.Arithmetic.rvTailTape
#print axioms IU862.Native.Arithmetic.physicalRectangle_spec
#print axioms IU862.Native.Arithmetic.vPhysicalRectangle
#print axioms IU862.Native.Arithmetic.physicalRectangle_empty
#print axioms IU862.Native.Arithmetic.physicalRectangle_eq_cyl
#print axioms IU862.Native.Arithmetic.joinedRoster_graph
#print axioms IU862.Native.Arithmetic.joinedRoster_read
#print axioms IU862.Native.Arithmetic.joined_roster_borel
#print axioms IU862.Native.Arithmetic.joined_roster_disjoint
#print axioms IU862.Native.Arithmetic.joined_roster_union
#print axioms IU862.Native.Arithmetic.countable_cut_sum_scale
#print axioms IU862.Native.Arithmetic.measured_clopen_physical_rectangle
#print axioms IU862.Native.Arithmetic.vPhysicalHeadCell
#print axioms IU862.Native.Arithmetic.physicalHeadRoster_graph
#print axioms IU862.Native.Arithmetic.physicalHeadRoster_read
#print axioms IU862.Native.Arithmetic.physicalHeadRoster_disjoint
#print axioms IU862.Native.Arithmetic.physicalHeadCell_mem_iff
#print axioms IU862.Native.Arithmetic.physicalHeadRoster_union
#print axioms IU862.Native.Arithmetic.physical_rectangle_clopen
#print axioms IU862.Native.Arithmetic.physicalHeadRoster_borel
#print axioms IU862.Native.Arithmetic.headHigh_local_from_grid
#print axioms IU862.Native.Arithmetic.headHigh_clopen_from_grid
#print axioms IU862.Native.Arithmetic.cut_le_of_not_has
#print axioms IU862.Native.Arithmetic.headDepth_mono
#print axioms IU862.Native.Arithmetic.tailDepth_mono
#print axioms IU862.Native.Arithmetic.headTail_succ_depth_widen
#print axioms IU862.Native.Arithmetic.physical_head_values
#print axioms IU862.Native.Arithmetic.clopen_is_borel
#print axioms IU862.Native.Arithmetic.actual_finite_head_weighted_bound
#print axioms IU862.Native.Arithmetic.degree_determination_from_actual_tower
#print axioms IU862.Native.Arithmetic.printed_determination_by_finite_marginals_8_6_1
#print axioms IU862.Native.Arithmetic.sumTo_head_grid_upper
#print axioms IU862.Native.Arithmetic.countable_head_grid_upper

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Arithmetic.shiftLawBank_graph,
    `IU862.Native.Arithmetic.shiftLawBank_read,
    `IU862.Native.Arithmetic.vShiftLawBank,
    `IU862.Native.Arithmetic.shiftLawBank_zero,
    `IU862.Native.Arithmetic.shifted_row_probabilities,
    `IU862.Native.Arithmetic.vRowWeightsParam,
    `IU862.Native.Arithmetic.vPrefixWeightParam,
    `IU862.Native.Arithmetic.vProductWeight,
    `IU862.Native.Arithmetic.vMarkedParam,
    `IU862.Native.Arithmetic.vClopenMassParam,
    `IU862.Native.Arithmetic.vProductClopen,
    `IU862.Native.Arithmetic.rawTailLaw_graph,
    `IU862.Native.Arithmetic.vRawTailLaw,
    `IU862.Native.Arithmetic.tailMeasureBank_graph,
    `IU862.Native.Arithmetic.tailMeasureBank_read,
    `IU862.Native.Arithmetic.tapeImage_rowsOfTapeEvent,
    `IU862.Native.Arithmetic.tailMeasureBank_root,
    `IU862.Native.Arithmetic.tailMeasureBank_empty,
    `IU862.Native.Arithmetic.raw_local_full_of_tail_extensions,
    `IU862.Native.Arithmetic.compact_producer_of_actual_tail_extensions,
    `IU862.Native.Arithmetic.degree_determination_from_actual_tail_extensions,
    `IU862.Native.Arithmetic.sections_raw_sub,
    `IU862.Native.Arithmetic.tapeImage_sub,
    `IU862.Native.Arithmetic.section_of_closed_tape_open_complement,
    `IU862.Native.Arithmetic.section_of_closed_tape_borel,
    `IU862.Native.Arithmetic.rowsOfClosedTape_gridHull,
    `IU862.Native.Arithmetic.closedTape_sectionBank_intersection,
    `IU862.Native.Arithmetic.tail_closedSection_is_inf,
    `IU862.Native.Arithmetic.twoRoster_graph,
    `IU862.Native.Arithmetic.twoRoster_read,
    `IU862.Native.Arithmetic.borel_empty,
    `IU862.Native.Arithmetic.twoRoster_borel,
    `IU862.Native.Arithmetic.twoRoster_union,
    `IU862.Native.Arithmetic.twoRoster_disjoint,
    `IU862.Native.Arithmetic.borel_union_two,
    `IU862.Native.Arithmetic.borel_diff_two,
    `IU862.Native.Arithmetic.probability_add_two,
    `IU862.Native.Arithmetic.probability_mono,
    `IU862.Native.Arithmetic.probability_complement_sum,
    `IU862.Native.Arithmetic.prefixUnion_borel,
    `IU862.Native.Arithmetic.disjointize_borel,
    `IU862.Native.Arithmetic.probability_values_maps,
    `IU862.Native.Arithmetic.probability_prefix_sum,
    `IU862.Native.Arithmetic.probability_continuity_below,
    `IU862.Native.Arithmetic.probability_cut_bounded,
    `IU862.Native.Arithmetic.probability_continuity_above,
    `IU862.Native.Arithmetic.dDegreeImageOfTape,
    `IU862.Native.Arithmetic.rational_cut_below_positive,
    `IU862.Native.Arithmetic.represented_row_positive_degree_image,
    `IU862.Native.Arithmetic.read_off_graph,
    `IU862.Native.Arithmetic.append_raw_mem,
    `IU862.Native.Arithmetic.append_grid_of_bits,
    `IU862.Native.Arithmetic.vCellMass,
    `IU862.Native.Arithmetic.cellMass_local,
    `IU862.Native.Arithmetic.cellMass_cut,
    `IU862.Native.Arithmetic.cellMass_decreases,
    `IU862.Native.Arithmetic.highCells_spec,
    `IU862.Native.Arithmetic.vHighCells,
    `IU862.Native.Arithmetic.highCells_clopen,
    `IU862.Native.Arithmetic.highBank_graph,
    `IU862.Native.Arithmetic.highBank_read,
    `IU862.Native.Arithmetic.highBank_maps,
    `IU862.Native.Arithmetic.highBank_decreases,
    `IU862.Native.Arithmetic.highLimit_spec,
    `IU862.Native.Arithmetic.highLimit_borel,
    `IU862.Native.Arithmetic.highLimit_positive,
    `IU862.Native.Arithmetic.highLimit_good_child,
    `IU862.Native.Arithmetic.genuine_rows_projective,
    `IU862.Native.Arithmetic.q_quarter_pair_lt,
    `IU862.Native.Arithmetic.tail_positive_extensions_of_grid_estimate,
    `IU862.Native.Arithmetic.degree_determination_from_actual_grid_estimate,
    `IU862.Native.Arithmetic.shiftLawBank_step,
    `IU862.Native.Arithmetic.shiftLawBank_at_zero,
    `IU862.Native.Arithmetic.headHigh_spec,
    `IU862.Native.Arithmetic.headHigh_same_actual_cells,
    `IU862.Native.Arithmetic.grid_estimate_of_finite_head_bound,
    `IU862.Native.Arithmetic.degree_determination_from_finite_head_bound,
    `IU862.Native.Arithmetic.numFirstRowAddr,
    `IU862.Native.Arithmetic.numTailRowAddr,
    `IU862.Native.Arithmetic.firstRowAddr_strict,
    `IU862.Native.Arithmetic.firstRowAddr_ge,
    `IU862.Native.Arithmetic.inserted_cp_add,
    `IU862.Native.Arithmetic.tailRowAddr_formula,
    `IU862.Native.Arithmetic.tailRowAddr_ge,
    `IU862.Native.Arithmetic.tailRowAddr_strict,
    `IU862.Native.Arithmetic.numAddrPrefixCut,
    `IU862.Native.Arithmetic.addrPrefixCut_spec,
    `IU862.Native.Arithmetic.headAddr_inside,
    `IU862.Native.Arithmetic.tailAddr_inside,
    `IU862.Native.Arithmetic.headDepth_spec,
    `IU862.Native.Arithmetic.tailDepth_spec,
    `IU862.Native.Arithmetic.firstRowTape_bits,
    `IU862.Native.Arithmetic.tailRowTape_bits,
    `IU862.Native.Arithmetic.tape_prefix_exact_head_tail,
    `IU862.Native.Arithmetic.fnHeadTailInterleave,
    `IU862.Native.Arithmetic.interleave_bits,
    `IU862.Native.Arithmetic.firstRowInterleave,
    `IU862.Native.Arithmetic.tailRowInterleave,
    `IU862.Native.Arithmetic.tape_exact_rectangle,
    `IU862.Native.Arithmetic.headTail_depth_widen,
    `IU862.Native.Arithmetic.head_row_event_literal,
    `IU862.Native.Arithmetic.tail_row_event_literal,
    `IU862.Native.Arithmetic.shiftedLawBank_one,
    `IU862.Native.Arithmetic.tailDepth_at_succ,
    `IU862.Native.Arithmetic.fold_pad_units,
    `IU862.Native.Arithmetic.tail_factor_is_actual_prefix,
    `IU862.Native.Arithmetic.prefixWeight_actual_head_tail_cylinder,
    `IU862.Native.Arithmetic.measured_tape_cylinder_head_tail,
    `IU862.Native.Arithmetic.rvTapeCylinder,
    `IU862.Native.Arithmetic.dWordLevel,
    `IU862.Native.Arithmetic.wordCylinder_unique,
    `IU862.Native.Arithmetic.vLabelCylinder,
    `IU862.Native.Arithmetic.labelRoster_graph,
    `IU862.Native.Arithmetic.labelRoster_read,
    `IU862.Native.Arithmetic.labelCylinder_clopen,
    `IU862.Native.Arithmetic.labelRoster_borel,
    `IU862.Native.Arithmetic.labelRoster_disjoint,
    `IU862.Native.Arithmetic.labelRoster_union,
    `IU862.Native.Arithmetic.labelRoster_probability,
    `IU862.Native.Arithmetic.unflatten_read_at,
    `IU862.Native.Arithmetic.row_succ_interleave,
    `IU862.Native.Arithmetic.append_first,
    `IU862.Native.Arithmetic.splice_one_interleave,
    `IU862.Native.Arithmetic.headTail_eta,
    `IU862.Native.Arithmetic.vPhysicalSection,
    `IU862.Native.Arithmetic.physicalSection_iff,
    `IU862.Native.Arithmetic.empty_raw_prefix,
    `IU862.Native.Arithmetic.physicalSection_same_head,
    `IU862.Native.Arithmetic.physicalSection_clopen,
    `IU862.Native.Arithmetic.rvTailTape,
    `IU862.Native.Arithmetic.physicalRectangle_spec,
    `IU862.Native.Arithmetic.vPhysicalRectangle,
    `IU862.Native.Arithmetic.physicalRectangle_empty,
    `IU862.Native.Arithmetic.physicalRectangle_eq_cyl,
    `IU862.Native.Arithmetic.joinedRoster_graph,
    `IU862.Native.Arithmetic.joinedRoster_read,
    `IU862.Native.Arithmetic.joined_roster_borel,
    `IU862.Native.Arithmetic.joined_roster_disjoint,
    `IU862.Native.Arithmetic.joined_roster_union,
    `IU862.Native.Arithmetic.countable_cut_sum_scale,
    `IU862.Native.Arithmetic.measured_clopen_physical_rectangle,
    `IU862.Native.Arithmetic.vPhysicalHeadCell,
    `IU862.Native.Arithmetic.physicalHeadRoster_graph,
    `IU862.Native.Arithmetic.physicalHeadRoster_read,
    `IU862.Native.Arithmetic.physicalHeadRoster_disjoint,
    `IU862.Native.Arithmetic.physicalHeadCell_mem_iff,
    `IU862.Native.Arithmetic.physicalHeadRoster_union,
    `IU862.Native.Arithmetic.physical_rectangle_clopen,
    `IU862.Native.Arithmetic.physicalHeadRoster_borel,
    `IU862.Native.Arithmetic.headHigh_local_from_grid,
    `IU862.Native.Arithmetic.headHigh_clopen_from_grid,
    `IU862.Native.Arithmetic.cut_le_of_not_has,
    `IU862.Native.Arithmetic.headDepth_mono,
    `IU862.Native.Arithmetic.tailDepth_mono,
    `IU862.Native.Arithmetic.headTail_succ_depth_widen,
    `IU862.Native.Arithmetic.physical_head_values,
    `IU862.Native.Arithmetic.clopen_is_borel,
    `IU862.Native.Arithmetic.actual_finite_head_weighted_bound,
    `IU862.Native.Arithmetic.degree_determination_from_actual_tower,
    `IU862.Native.Arithmetic.printed_determination_by_finite_marginals_8_6_1,
    `IU862.Native.Arithmetic.sumTo_head_grid_upper,
    `IU862.Native.Arithmetic.countable_head_grid_upper]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
