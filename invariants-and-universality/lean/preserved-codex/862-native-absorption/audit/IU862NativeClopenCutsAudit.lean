import Lean
import IU862NativeClopenCuts

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Iteration.Raw.additive_mem
#print axioms IU862.Native.Iteration.Raw.rvChildTape
#print axioms IU862.Native.Iteration.Raw.vMergeValue
#print axioms IU862.Native.Iteration.Raw.merge_graph
#print axioms IU862.Native.Iteration.Raw.merge_read
#print axioms IU862.Native.Iteration.Raw.graphOn_eq
#print axioms IU862.Native.Iteration.Raw.maps_eq_at
#print axioms IU862.Native.Iteration.Raw.merge_maps
#print axioms IU862.Native.Iteration.Raw.vMergeAt
#print axioms IU862.Native.Iteration.Raw.dMergeTrace
#print axioms IU862.Native.Iteration.Raw.mergeTrace_exists
#print axioms IU862.Native.Iteration.Raw.mergeTrace_drop
#print axioms IU862.Native.Iteration.Raw.mergeTrace_unique
#print axioms IU862.Native.Iteration.Raw.vReduce
#print axioms IU862.Native.Iteration.Raw.reduce_of_trace
#print axioms IU862.Native.Iteration.Raw.reduce_mem
#print axioms IU862.Native.Iteration.Raw.reduce_zero
#print axioms IU862.Native.Iteration.Raw.reduce_succ
#print axioms IU862.Native.Iteration.Raw.tape_prefix_lower
#print axioms IU862.Native.Iteration.Raw.tapeLocal_mono
#print axioms IU862.Native.Iteration.Raw.child_prefix_succ
#print axioms IU862.Native.Iteration.Raw.merge_local
#print axioms IU862.Native.Iteration.Raw.dTapeLocal
#print axioms IU862.Native.Iteration.Raw.dFunctionLocal
#print axioms IU862.Native.Iteration.Raw.reduce_local
#print axioms IU862.Native.Iteration.Raw.vMarkValue
#print axioms IU862.Native.Iteration.Raw.marked_graph
#print axioms IU862.Native.Iteration.Raw.vMarked
#print axioms IU862.Native.Iteration.Raw.marked_read
#print axioms IU862.Native.Iteration.Raw.marked_maps
#print axioms IU862.Native.Iteration.Raw.marked_local
#print axioms IU862.Native.Iteration.Raw.marked_refine
#print axioms IU862.Native.Iteration.Raw.vClopenValueAt
#print axioms IU862.Native.Iteration.Raw.clopen_value_mem
#print axioms IU862.Native.Iteration.Raw.clopen_value_independent_of_point
#print axioms IU862.Native.Iteration.Raw.clopen_value_refine
#print axioms IU862.Native.Iteration.Raw.clopen_value_widen
#print axioms IU862.Native.Iteration.Raw.clopen_value_depth_invariant
#print axioms IU862.Native.Iteration.Raw.vClopenMass
#print axioms IU862.Native.Iteration.Raw.mass_of_depth
#print axioms IU862.Native.Iteration.Raw.dClopen
#print axioms IU862.Native.Iteration.Raw.clopenSpace_spec
#print axioms IU862.Native.Iteration.Raw.clopenLaw_graph
#print axioms IU862.Native.Iteration.Raw.clopenLaw_maps
#print axioms IU862.Native.Iteration.Raw.add_interchange
#print axioms IU862.Native.Iteration.Raw.pointAdd_graph
#print axioms IU862.Native.Iteration.Raw.pointAdd_read
#print axioms IU862.Native.Iteration.Raw.vPointAdd
#print axioms IU862.Native.Iteration.Raw.pointAdd_maps
#print axioms IU862.Native.Iteration.Raw.merge_pointAdd
#print axioms IU862.Native.Iteration.Raw.reduce_pointAdd
#print axioms IU862.Native.Iteration.Raw.marked_disjoint_union
#print axioms IU862.Native.Iteration.Raw.clopen_value_disjoint_union
#print axioms IU862.Native.Iteration.Raw.clopen_disjoint_union
#print axioms IU862.Native.Iteration.Raw.clopen_empty
#print axioms IU862.Native.Iteration.Raw.clopen_full
#print axioms IU862.Native.Iteration.Raw.clopen_mass_empty
#print axioms IU862.Native.Iteration.Raw.clopen_mass_full
#print axioms IU862.Native.Iteration.Raw.projective_clopen_content
#print axioms IU862.Native.Iteration.Raw.dGoodCover
#print axioms IU862.Native.Iteration.Raw.cylinder_matches_label
#print axioms IU862.Native.Iteration.Raw.extend_pre
#print axioms IU862.Native.Iteration.Raw.good_cover_child
#print axioms IU862.Native.Iteration.Raw.numExtend
#print axioms IU862.Native.Iteration.Raw.numNextCover
#print axioms IU862.Native.Iteration.Raw.numCoverNode
#print axioms IU862.Native.Iteration.Raw.coverNode_zero
#print axioms IU862.Native.Iteration.Raw.coverNode_succ
#print axioms IU862.Native.Iteration.Raw.coverNode_good
#print axioms IU862.Native.Iteration.Raw.level_length
#print axioms IU862.Native.Iteration.Raw.coverNode_prefix
#print axioms IU862.Native.Iteration.Raw.coverBranch_cylinder
#print axioms IU862.Native.Iteration.Raw.compact_countable_open_cover
#print axioms IU862.Native.Iteration.Raw.tapeLocal_open
#print axioms IU862.Native.Iteration.Raw.tapeLocal_closed
#print axioms IU862.Native.Iteration.Raw.dPrefixHit
#print axioms IU862.Native.Iteration.Raw.prefixUnion_spec
#print axioms IU862.Native.Iteration.Raw.vPrefixUnion
#print axioms IU862.Native.Iteration.Raw.prefixUnion_zero
#print axioms IU862.Native.Iteration.Raw.prefixUnion_chain
#print axioms IU862.Native.Iteration.Raw.prefixUnion_succ
#print axioms IU862.Native.Iteration.Raw.prefixUnion_clopen
#print axioms IU862.Native.Iteration.Raw.prefixUnion_partition
#print axioms IU862.Native.Iteration.Raw.prefixSums_graph
#print axioms IU862.Native.Iteration.Raw.prefixSums_read
#print axioms IU862.Native.Iteration.Raw.prefixSums_maps
#print axioms IU862.Native.Iteration.Raw.prefixSums_zero
#print axioms IU862.Native.Iteration.Raw.prefixSums_succ
#print axioms IU862.Native.Iteration.Raw.clopen_finite_subcover
#print axioms IU862.Native.Iteration.Raw.premeasure_stabilizes
#print axioms IU862.Native.Iteration.Raw.vPulseValue
#print axioms IU862.Native.Iteration.Raw.pulse_graph
#print axioms IU862.Native.Iteration.Raw.pulse_read
#print axioms IU862.Native.Iteration.Raw.vPulse
#print axioms IU862.Native.Iteration.Raw.pulse_maps
#print axioms IU862.Native.Iteration.Raw.tape_prefix_to_child
#print axioms IU862.Native.Iteration.Raw.merge_pulse
#print axioms IU862.Native.Iteration.Raw.reduce_pulse
#print axioms IU862.Native.Iteration.Raw.tapeCylinder_clopen
#print axioms IU862.Native.Iteration.Raw.marked_cylinder
#print axioms IU862.Native.Iteration.Raw.clopen_mass_cylinder
#print axioms IU862.Native.Iteration.Raw.tapeImage_spec
#print axioms IU862.Native.Iteration.Raw.vTapeImage
#print axioms IU862.Native.Iteration.Raw.tapeImage_mono
#print axioms IU862.Native.Iteration.Raw.tapeImage_flatten
#print axioms IU862.Native.Iteration.Raw.gridTape_local
#print axioms IU862.Native.Iteration.Raw.gridTape_clopen
#print axioms IU862.Native.Iteration.Raw.tapeSectionBank_read
#print axioms IU862.Native.Iteration.Raw.tapeSectionBank_clopen
#print axioms IU862.Native.Iteration.Raw.tapeSectionBank_decreasing
#print axioms IU862.Native.Iteration.Raw.tapeSectionBank_intersection
#print axioms IU862.Native.Iteration.Raw.compact_section_forced_from_clopen
#print axioms IU862.Native.Iteration.Raw.dInsideCylinder
#print axioms IU862.Native.Iteration.Raw.openTile_spec
#print axioms IU862.Native.Iteration.Raw.vOpenTile
#print axioms IU862.Native.Iteration.Raw.openTile_clopen
#print axioms IU862.Native.Iteration.Raw.openTile_increasing
#print axioms IU862.Native.Iteration.Raw.openTile_sub
#print axioms IU862.Native.Iteration.Raw.openTile_union
#print axioms IU862.Native.Iteration.Raw.openTileBank_graph
#print axioms IU862.Native.Iteration.Raw.openTileBank_read
#print axioms IU862.Native.Iteration.Raw.openTileBank_clopen
#print axioms IU862.Native.Iteration.Raw.valueUnion_spec
#print axioms IU862.Native.Iteration.Raw.unionValues_spec
#print axioms IU862.Native.Iteration.Raw.cutSup_unique
#print axioms IU862.Native.Iteration.Raw.cutSup_of_union
#print axioms IU862.Native.Iteration.Raw.cutSup_congr
#print axioms IU862.Native.Iteration.Raw.open_mass_is_cut_sup
#print axioms IU862.Native.Iteration.Raw.open_mass_forced
#print axioms IU862.Native.Iteration.Raw.dBeforeCut
#print axioms IU862.Native.Iteration.Raw.dLowerCut
#print axioms IU862.Native.Iteration.Raw.cutCarrier_spec
#print axioms IU862.Native.Iteration.Raw.lowerCut_union
#print axioms IU862.Native.Iteration.Raw.bounded_cuts_supremum
#print axioms IU862.Native.Iteration.Raw.roundedInf_spec
#print axioms IU862.Native.Iteration.Raw.bounded_cuts_infimum
#print axioms IU862.Native.Iteration.Raw.open_mass_forced_on_cuts
#print axioms IU862.Native.Iteration.Raw.compact_section_rounded_inf

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Iteration.Raw.additive_mem,
    `IU862.Native.Iteration.Raw.rvChildTape,
    `IU862.Native.Iteration.Raw.vMergeValue,
    `IU862.Native.Iteration.Raw.merge_graph,
    `IU862.Native.Iteration.Raw.merge_read,
    `IU862.Native.Iteration.Raw.graphOn_eq,
    `IU862.Native.Iteration.Raw.maps_eq_at,
    `IU862.Native.Iteration.Raw.merge_maps,
    `IU862.Native.Iteration.Raw.vMergeAt,
    `IU862.Native.Iteration.Raw.dMergeTrace,
    `IU862.Native.Iteration.Raw.mergeTrace_exists,
    `IU862.Native.Iteration.Raw.mergeTrace_drop,
    `IU862.Native.Iteration.Raw.mergeTrace_unique,
    `IU862.Native.Iteration.Raw.vReduce,
    `IU862.Native.Iteration.Raw.reduce_of_trace,
    `IU862.Native.Iteration.Raw.reduce_mem,
    `IU862.Native.Iteration.Raw.reduce_zero,
    `IU862.Native.Iteration.Raw.reduce_succ,
    `IU862.Native.Iteration.Raw.tape_prefix_lower,
    `IU862.Native.Iteration.Raw.tapeLocal_mono,
    `IU862.Native.Iteration.Raw.child_prefix_succ,
    `IU862.Native.Iteration.Raw.merge_local,
    `IU862.Native.Iteration.Raw.dTapeLocal,
    `IU862.Native.Iteration.Raw.dFunctionLocal,
    `IU862.Native.Iteration.Raw.reduce_local,
    `IU862.Native.Iteration.Raw.vMarkValue,
    `IU862.Native.Iteration.Raw.marked_graph,
    `IU862.Native.Iteration.Raw.vMarked,
    `IU862.Native.Iteration.Raw.marked_read,
    `IU862.Native.Iteration.Raw.marked_maps,
    `IU862.Native.Iteration.Raw.marked_local,
    `IU862.Native.Iteration.Raw.marked_refine,
    `IU862.Native.Iteration.Raw.vClopenValueAt,
    `IU862.Native.Iteration.Raw.clopen_value_mem,
    `IU862.Native.Iteration.Raw.clopen_value_independent_of_point,
    `IU862.Native.Iteration.Raw.clopen_value_refine,
    `IU862.Native.Iteration.Raw.clopen_value_widen,
    `IU862.Native.Iteration.Raw.clopen_value_depth_invariant,
    `IU862.Native.Iteration.Raw.vClopenMass,
    `IU862.Native.Iteration.Raw.mass_of_depth,
    `IU862.Native.Iteration.Raw.dClopen,
    `IU862.Native.Iteration.Raw.clopenSpace_spec,
    `IU862.Native.Iteration.Raw.clopenLaw_graph,
    `IU862.Native.Iteration.Raw.clopenLaw_maps,
    `IU862.Native.Iteration.Raw.add_interchange,
    `IU862.Native.Iteration.Raw.pointAdd_graph,
    `IU862.Native.Iteration.Raw.pointAdd_read,
    `IU862.Native.Iteration.Raw.vPointAdd,
    `IU862.Native.Iteration.Raw.pointAdd_maps,
    `IU862.Native.Iteration.Raw.merge_pointAdd,
    `IU862.Native.Iteration.Raw.reduce_pointAdd,
    `IU862.Native.Iteration.Raw.marked_disjoint_union,
    `IU862.Native.Iteration.Raw.clopen_value_disjoint_union,
    `IU862.Native.Iteration.Raw.clopen_disjoint_union,
    `IU862.Native.Iteration.Raw.clopen_empty,
    `IU862.Native.Iteration.Raw.clopen_full,
    `IU862.Native.Iteration.Raw.clopen_mass_empty,
    `IU862.Native.Iteration.Raw.clopen_mass_full,
    `IU862.Native.Iteration.Raw.projective_clopen_content,
    `IU862.Native.Iteration.Raw.dGoodCover,
    `IU862.Native.Iteration.Raw.cylinder_matches_label,
    `IU862.Native.Iteration.Raw.extend_pre,
    `IU862.Native.Iteration.Raw.good_cover_child,
    `IU862.Native.Iteration.Raw.numExtend,
    `IU862.Native.Iteration.Raw.numNextCover,
    `IU862.Native.Iteration.Raw.numCoverNode,
    `IU862.Native.Iteration.Raw.coverNode_zero,
    `IU862.Native.Iteration.Raw.coverNode_succ,
    `IU862.Native.Iteration.Raw.coverNode_good,
    `IU862.Native.Iteration.Raw.level_length,
    `IU862.Native.Iteration.Raw.coverNode_prefix,
    `IU862.Native.Iteration.Raw.coverBranch_cylinder,
    `IU862.Native.Iteration.Raw.compact_countable_open_cover,
    `IU862.Native.Iteration.Raw.tapeLocal_open,
    `IU862.Native.Iteration.Raw.tapeLocal_closed,
    `IU862.Native.Iteration.Raw.dPrefixHit,
    `IU862.Native.Iteration.Raw.prefixUnion_spec,
    `IU862.Native.Iteration.Raw.vPrefixUnion,
    `IU862.Native.Iteration.Raw.prefixUnion_zero,
    `IU862.Native.Iteration.Raw.prefixUnion_chain,
    `IU862.Native.Iteration.Raw.prefixUnion_succ,
    `IU862.Native.Iteration.Raw.prefixUnion_clopen,
    `IU862.Native.Iteration.Raw.prefixUnion_partition,
    `IU862.Native.Iteration.Raw.prefixSums_graph,
    `IU862.Native.Iteration.Raw.prefixSums_read,
    `IU862.Native.Iteration.Raw.prefixSums_maps,
    `IU862.Native.Iteration.Raw.prefixSums_zero,
    `IU862.Native.Iteration.Raw.prefixSums_succ,
    `IU862.Native.Iteration.Raw.clopen_finite_subcover,
    `IU862.Native.Iteration.Raw.premeasure_stabilizes,
    `IU862.Native.Iteration.Raw.vPulseValue,
    `IU862.Native.Iteration.Raw.pulse_graph,
    `IU862.Native.Iteration.Raw.pulse_read,
    `IU862.Native.Iteration.Raw.vPulse,
    `IU862.Native.Iteration.Raw.pulse_maps,
    `IU862.Native.Iteration.Raw.tape_prefix_to_child,
    `IU862.Native.Iteration.Raw.merge_pulse,
    `IU862.Native.Iteration.Raw.reduce_pulse,
    `IU862.Native.Iteration.Raw.tapeCylinder_clopen,
    `IU862.Native.Iteration.Raw.marked_cylinder,
    `IU862.Native.Iteration.Raw.clopen_mass_cylinder,
    `IU862.Native.Iteration.Raw.tapeImage_spec,
    `IU862.Native.Iteration.Raw.vTapeImage,
    `IU862.Native.Iteration.Raw.tapeImage_mono,
    `IU862.Native.Iteration.Raw.tapeImage_flatten,
    `IU862.Native.Iteration.Raw.gridTape_local,
    `IU862.Native.Iteration.Raw.gridTape_clopen,
    `IU862.Native.Iteration.Raw.tapeSectionBank_read,
    `IU862.Native.Iteration.Raw.tapeSectionBank_clopen,
    `IU862.Native.Iteration.Raw.tapeSectionBank_decreasing,
    `IU862.Native.Iteration.Raw.tapeSectionBank_intersection,
    `IU862.Native.Iteration.Raw.compact_section_forced_from_clopen,
    `IU862.Native.Iteration.Raw.dInsideCylinder,
    `IU862.Native.Iteration.Raw.openTile_spec,
    `IU862.Native.Iteration.Raw.vOpenTile,
    `IU862.Native.Iteration.Raw.openTile_clopen,
    `IU862.Native.Iteration.Raw.openTile_increasing,
    `IU862.Native.Iteration.Raw.openTile_sub,
    `IU862.Native.Iteration.Raw.openTile_union,
    `IU862.Native.Iteration.Raw.openTileBank_graph,
    `IU862.Native.Iteration.Raw.openTileBank_read,
    `IU862.Native.Iteration.Raw.openTileBank_clopen,
    `IU862.Native.Iteration.Raw.valueUnion_spec,
    `IU862.Native.Iteration.Raw.unionValues_spec,
    `IU862.Native.Iteration.Raw.cutSup_unique,
    `IU862.Native.Iteration.Raw.cutSup_of_union,
    `IU862.Native.Iteration.Raw.cutSup_congr,
    `IU862.Native.Iteration.Raw.open_mass_is_cut_sup,
    `IU862.Native.Iteration.Raw.open_mass_forced,
    `IU862.Native.Iteration.Raw.dBeforeCut,
    `IU862.Native.Iteration.Raw.dLowerCut,
    `IU862.Native.Iteration.Raw.cutCarrier_spec,
    `IU862.Native.Iteration.Raw.lowerCut_union,
    `IU862.Native.Iteration.Raw.bounded_cuts_supremum,
    `IU862.Native.Iteration.Raw.roundedInf_spec,
    `IU862.Native.Iteration.Raw.bounded_cuts_infimum,
    `IU862.Native.Iteration.Raw.open_mass_forced_on_cuts,
    `IU862.Native.Iteration.Raw.compact_section_rounded_inf]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
