import Lean
import IU862NativeProductGridBank

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Iteration.Raw.cp_surj_internal
#print axioms IU862.Native.Iteration.Raw.cp_undo_internal
#print axioms IU862.Native.Iteration.Raw.cp_col_strict
#print axioms IU862.Native.Iteration.Raw.cp_row_strict
#print axioms IU862.Native.Iteration.Raw.fnFlatBits
#print axioms IU862.Native.Iteration.Raw.vFlatten
#print axioms IU862.Native.Iteration.Raw.flatten_bit
#print axioms IU862.Native.Iteration.Raw.unflatten_graph
#print axioms IU862.Native.Iteration.Raw.unflatten_raw
#print axioms IU862.Native.Iteration.Raw.vUnflatten
#print axioms IU862.Native.Iteration.Raw.unflatten_bit
#print axioms IU862.Native.Iteration.Raw.flatten_unflatten
#print axioms IU862.Native.Iteration.Raw.view_cancel_of_real
#print axioms IU862.Native.Iteration.Raw.unflatten_flatten
#print axioms IU862.Native.Iteration.Raw.dRowMatch
#print axioms IU862.Native.Iteration.Raw.rowEvent_spec
#print axioms IU862.Native.Iteration.Raw.vRowEvent
#print axioms IU862.Native.Iteration.Raw.rowEvent_full
#print axioms IU862.Native.Iteration.Raw.tapePrefix_iff_rectangle
#print axioms IU862.Native.Iteration.Raw.tapePrefix_same_rows
#print axioms IU862.Native.Iteration.Raw.grid_has_tape_bound
#print axioms IU862.Native.Iteration.Raw.tape_prefix_controls_grid
#print axioms IU862.Native.Iteration.Raw.grid_controls_tape_prefix
#print axioms IU862.Native.Iteration.Raw.child_tape_bit
#print axioms IU862.Native.Iteration.Raw.child_tape_prefix
#print axioms IU862.Native.Iteration.Raw.rowEvent_step_unaffected
#print axioms IU862.Native.Iteration.Raw.rowEvent_step_active
#print axioms IU862.Native.Iteration.Raw.two_bits
#print axioms IU862.Native.Iteration.Raw.rowEvent_binary_partition
#print axioms IU862.Native.Iteration.Raw.rowEvent_binary_disjoint
#print axioms IU862.Native.Iteration.Raw.dTapePrefix
#print axioms IU862.Native.Iteration.Raw.tapeCylinder_spec
#print axioms IU862.Native.Iteration.Raw.row_column_prefix
#print axioms IU862.Native.Iteration.Raw.rowEvent_is_cylinder
#print axioms IU862.Native.Iteration.Raw.vApply2
#print axioms IU862.Native.Iteration.Raw.scalar_mul_mem
#print axioms IU862.Native.Iteration.Raw.dMulTrace
#print axioms IU862.Native.Iteration.Raw.mulTrace_exists
#print axioms IU862.Native.Iteration.Raw.mulTrace_congr
#print axioms IU862.Native.Iteration.Raw.vFoldProduct
#print axioms IU862.Native.Iteration.Raw.fold_of_trace
#print axioms IU862.Native.Iteration.Raw.fold_mem
#print axioms IU862.Native.Iteration.Raw.fold_zero
#print axioms IU862.Native.Iteration.Raw.fold_succ
#print axioms IU862.Native.Iteration.Raw.fold_congr
#print axioms IU862.Native.Iteration.Raw.fold_split_at
#print axioms IU862.Native.Iteration.Raw.rowWeights_graph
#print axioms IU862.Native.Iteration.Raw.rowWeights_read
#print axioms IU862.Native.Iteration.Raw.vRowWeights
#print axioms IU862.Native.Iteration.Raw.rowEvent_borel
#print axioms IU862.Native.Iteration.Raw.rowWeights_maps
#print axioms IU862.Native.Iteration.Raw.vPrefixWeight
#print axioms IU862.Native.Iteration.Raw.prefixWeight_eq
#print axioms IU862.Native.Iteration.Raw.prefixWeight_binary
#print axioms IU862.Native.Iteration.Raw.cylinderWeight_graph
#print axioms IU862.Native.Iteration.Raw.cylinderWeight_read
#print axioms IU862.Native.Iteration.Raw.cylinderWeight_maps
#print axioms IU862.Native.Iteration.Raw.independent_projective_cylinders
#print axioms IU862.Native.Iteration.Raw.numGridDepth
#print axioms IU862.Native.Iteration.Raw.vGridLabel
#print axioms IU862.Native.Iteration.Raw.gridLabels_spec
#print axioms IU862.Native.Iteration.Raw.vGridLabels
#print axioms IU862.Native.Iteration.Raw.gridLabel_level
#print axioms IU862.Native.Iteration.Raw.gridLabel_finite
#print axioms IU862.Native.Iteration.Raw.grid_decided_label
#print axioms IU862.Native.Iteration.Raw.wordTape_in
#print axioms IU862.Native.Iteration.Raw.rvWordTape
#print axioms IU862.Native.Iteration.Raw.wordTape_label
#print axioms IU862.Native.Iteration.Raw.member_grid_iff_in_word
#print axioms IU862.Native.Iteration.Raw.grid_words_disjoint
#print axioms IU862.Native.Iteration.Raw.gridWeights_graph
#print axioms IU862.Native.Iteration.Raw.gridWeights_maps
#print axioms IU862.Native.Iteration.Raw.gridWeights_actual_factor
#print axioms IU862.Native.Iteration.Raw.grid_word_compact_intersection
#print axioms IU862.Native.Iteration.Raw.compactLabelBank_read

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Iteration.Raw.cp_surj_internal,
    `IU862.Native.Iteration.Raw.cp_undo_internal,
    `IU862.Native.Iteration.Raw.cp_col_strict,
    `IU862.Native.Iteration.Raw.cp_row_strict,
    `IU862.Native.Iteration.Raw.fnFlatBits,
    `IU862.Native.Iteration.Raw.vFlatten,
    `IU862.Native.Iteration.Raw.flatten_bit,
    `IU862.Native.Iteration.Raw.unflatten_graph,
    `IU862.Native.Iteration.Raw.unflatten_raw,
    `IU862.Native.Iteration.Raw.vUnflatten,
    `IU862.Native.Iteration.Raw.unflatten_bit,
    `IU862.Native.Iteration.Raw.flatten_unflatten,
    `IU862.Native.Iteration.Raw.view_cancel_of_real,
    `IU862.Native.Iteration.Raw.unflatten_flatten,
    `IU862.Native.Iteration.Raw.dRowMatch,
    `IU862.Native.Iteration.Raw.rowEvent_spec,
    `IU862.Native.Iteration.Raw.vRowEvent,
    `IU862.Native.Iteration.Raw.rowEvent_full,
    `IU862.Native.Iteration.Raw.tapePrefix_iff_rectangle,
    `IU862.Native.Iteration.Raw.tapePrefix_same_rows,
    `IU862.Native.Iteration.Raw.grid_has_tape_bound,
    `IU862.Native.Iteration.Raw.tape_prefix_controls_grid,
    `IU862.Native.Iteration.Raw.grid_controls_tape_prefix,
    `IU862.Native.Iteration.Raw.child_tape_bit,
    `IU862.Native.Iteration.Raw.child_tape_prefix,
    `IU862.Native.Iteration.Raw.rowEvent_step_unaffected,
    `IU862.Native.Iteration.Raw.rowEvent_step_active,
    `IU862.Native.Iteration.Raw.two_bits,
    `IU862.Native.Iteration.Raw.rowEvent_binary_partition,
    `IU862.Native.Iteration.Raw.rowEvent_binary_disjoint,
    `IU862.Native.Iteration.Raw.dTapePrefix,
    `IU862.Native.Iteration.Raw.tapeCylinder_spec,
    `IU862.Native.Iteration.Raw.row_column_prefix,
    `IU862.Native.Iteration.Raw.rowEvent_is_cylinder,
    `IU862.Native.Iteration.Raw.vApply2,
    `IU862.Native.Iteration.Raw.scalar_mul_mem,
    `IU862.Native.Iteration.Raw.dMulTrace,
    `IU862.Native.Iteration.Raw.mulTrace_exists,
    `IU862.Native.Iteration.Raw.mulTrace_congr,
    `IU862.Native.Iteration.Raw.vFoldProduct,
    `IU862.Native.Iteration.Raw.fold_of_trace,
    `IU862.Native.Iteration.Raw.fold_mem,
    `IU862.Native.Iteration.Raw.fold_zero,
    `IU862.Native.Iteration.Raw.fold_succ,
    `IU862.Native.Iteration.Raw.fold_congr,
    `IU862.Native.Iteration.Raw.fold_split_at,
    `IU862.Native.Iteration.Raw.rowWeights_graph,
    `IU862.Native.Iteration.Raw.rowWeights_read,
    `IU862.Native.Iteration.Raw.vRowWeights,
    `IU862.Native.Iteration.Raw.rowEvent_borel,
    `IU862.Native.Iteration.Raw.rowWeights_maps,
    `IU862.Native.Iteration.Raw.vPrefixWeight,
    `IU862.Native.Iteration.Raw.prefixWeight_eq,
    `IU862.Native.Iteration.Raw.prefixWeight_binary,
    `IU862.Native.Iteration.Raw.cylinderWeight_graph,
    `IU862.Native.Iteration.Raw.cylinderWeight_read,
    `IU862.Native.Iteration.Raw.cylinderWeight_maps,
    `IU862.Native.Iteration.Raw.independent_projective_cylinders,
    `IU862.Native.Iteration.Raw.numGridDepth,
    `IU862.Native.Iteration.Raw.vGridLabel,
    `IU862.Native.Iteration.Raw.gridLabels_spec,
    `IU862.Native.Iteration.Raw.vGridLabels,
    `IU862.Native.Iteration.Raw.gridLabel_level,
    `IU862.Native.Iteration.Raw.gridLabel_finite,
    `IU862.Native.Iteration.Raw.grid_decided_label,
    `IU862.Native.Iteration.Raw.wordTape_in,
    `IU862.Native.Iteration.Raw.rvWordTape,
    `IU862.Native.Iteration.Raw.wordTape_label,
    `IU862.Native.Iteration.Raw.member_grid_iff_in_word,
    `IU862.Native.Iteration.Raw.grid_words_disjoint,
    `IU862.Native.Iteration.Raw.gridWeights_graph,
    `IU862.Native.Iteration.Raw.gridWeights_maps,
    `IU862.Native.Iteration.Raw.gridWeights_actual_factor,
    `IU862.Native.Iteration.Raw.grid_word_compact_intersection,
    `IU862.Native.Iteration.Raw.compactLabelBank_read]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
