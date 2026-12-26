import Lean
import IU862NativePositiveSections

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Iteration.Raw.rawSpace_spec
#print axioms IU862.Native.Iteration.Raw.grid_refl
#print axioms IU862.Native.Iteration.Raw.grid_symm
#print axioms IU862.Native.Iteration.Raw.grid_trans
#print axioms IU862.Native.Iteration.Raw.grid_lower
#print axioms IU862.Native.Iteration.Raw.dGrid
#print axioms IU862.Native.Iteration.Raw.gridHull_spec
#print axioms IU862.Native.Iteration.Raw.vGridHull
#print axioms IU862.Native.Iteration.Raw.gridHull_gridDecided
#print axioms IU862.Native.Iteration.Raw.gridHull_decreasing
#print axioms IU862.Native.Iteration.Raw.bounded_rows_cylinder_transfer
#print axioms IU862.Native.Iteration.Raw.rows_cylinder_gridBound
#print axioms IU862.Native.Iteration.Raw.gridHull_intersection
#print axioms IU862.Native.Iteration.Raw.gridHullBank_read
#print axioms IU862.Native.Iteration.Raw.vSpliceValue
#print axioms IU862.Native.Iteration.Raw.splice_graph
#print axioms IU862.Native.Iteration.Raw.vSplice
#print axioms IU862.Native.Iteration.Raw.splice_read
#print axioms IU862.Native.Iteration.Raw.splice_in_raw
#print axioms IU862.Native.Iteration.Raw.cut_plus_right
#print axioms IU862.Native.Iteration.Raw.splice_read_tail
#print axioms IU862.Native.Iteration.Raw.cut_le_first
#print axioms IU862.Native.Iteration.Raw.splice_grid
#print axioms IU862.Native.Iteration.Raw.splice_one_assoc
#print axioms IU862.Native.Iteration.Raw.section_spec
#print axioms IU862.Native.Iteration.Raw.vSection
#print axioms IU862.Native.Iteration.Raw.section_one_row
#print axioms IU862.Native.Iteration.Raw.section_grid_decided
#print axioms IU862.Native.Iteration.Raw.section_same_prefix_grid
#print axioms IU862.Native.Iteration.Raw.section_of_intersection
#print axioms IU862.Native.Iteration.Raw.approxSectionBank_read
#print axioms IU862.Native.Iteration.Raw.approxSectionBank_decreasing
#print axioms IU862.Native.Iteration.Raw.values_read
#print axioms IU862.Native.Iteration.Raw.evalValues_read
#print axioms IU862.Native.Iteration.Raw.cutInf_unique
#print axioms IU862.Native.Iteration.Raw.cutInf_congr
#print axioms IU862.Native.Iteration.Raw.maps_on_omega
#print axioms IU862.Native.Iteration.Raw.fixed_section_measure_limit
#print axioms IU862.Native.Iteration.Raw.grid_measure_limit
#print axioms IU862.Native.Iteration.Raw.sectionMass_graph
#print axioms IU862.Native.Iteration.Raw.sectionMass_read
#print axioms IU862.Native.Iteration.Raw.vSectionMass
#print axioms IU862.Native.Iteration.Raw.approxMassBank_read
#print axioms IU862.Native.Iteration.Raw.compact_product_identity
#print axioms IU862.Native.Iteration.Raw.vRawSpace
#print axioms IU862.Native.Iteration.Raw.dPositivePrefix
#print axioms IU862.Native.Iteration.Raw.positivePrefix_spec
#print axioms IU862.Native.Iteration.Raw.vPositivePrefix
#print axioms IU862.Native.Iteration.Raw.positivePrefixBank_read
#print axioms IU862.Native.Iteration.Raw.splice_restrict
#print axioms IU862.Native.Iteration.Raw.splice_zero_raw
#print axioms IU862.Native.Iteration.Raw.positive_root
#print axioms IU862.Native.Iteration.Raw.positivePrefix_witnesses
#print axioms IU862.Native.Iteration.Raw.one_row_eta
#print axioms IU862.Native.Iteration.Raw.append_represents
#print axioms IU862.Native.Iteration.Raw.restrict_raw_append
#print axioms IU862.Native.Iteration.Raw.rawLocalFull_of_section_product
#print axioms IU862.Native.Iteration.Raw.prefix_cover_from_section_laws

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Iteration.Raw.rawSpace_spec,
    `IU862.Native.Iteration.Raw.grid_refl,
    `IU862.Native.Iteration.Raw.grid_symm,
    `IU862.Native.Iteration.Raw.grid_trans,
    `IU862.Native.Iteration.Raw.grid_lower,
    `IU862.Native.Iteration.Raw.dGrid,
    `IU862.Native.Iteration.Raw.gridHull_spec,
    `IU862.Native.Iteration.Raw.vGridHull,
    `IU862.Native.Iteration.Raw.gridHull_gridDecided,
    `IU862.Native.Iteration.Raw.gridHull_decreasing,
    `IU862.Native.Iteration.Raw.bounded_rows_cylinder_transfer,
    `IU862.Native.Iteration.Raw.rows_cylinder_gridBound,
    `IU862.Native.Iteration.Raw.gridHull_intersection,
    `IU862.Native.Iteration.Raw.gridHullBank_read,
    `IU862.Native.Iteration.Raw.vSpliceValue,
    `IU862.Native.Iteration.Raw.splice_graph,
    `IU862.Native.Iteration.Raw.vSplice,
    `IU862.Native.Iteration.Raw.splice_read,
    `IU862.Native.Iteration.Raw.splice_in_raw,
    `IU862.Native.Iteration.Raw.cut_plus_right,
    `IU862.Native.Iteration.Raw.splice_read_tail,
    `IU862.Native.Iteration.Raw.cut_le_first,
    `IU862.Native.Iteration.Raw.splice_grid,
    `IU862.Native.Iteration.Raw.splice_one_assoc,
    `IU862.Native.Iteration.Raw.section_spec,
    `IU862.Native.Iteration.Raw.vSection,
    `IU862.Native.Iteration.Raw.section_one_row,
    `IU862.Native.Iteration.Raw.section_grid_decided,
    `IU862.Native.Iteration.Raw.section_same_prefix_grid,
    `IU862.Native.Iteration.Raw.section_of_intersection,
    `IU862.Native.Iteration.Raw.approxSectionBank_read,
    `IU862.Native.Iteration.Raw.approxSectionBank_decreasing,
    `IU862.Native.Iteration.Raw.values_read,
    `IU862.Native.Iteration.Raw.evalValues_read,
    `IU862.Native.Iteration.Raw.cutInf_unique,
    `IU862.Native.Iteration.Raw.cutInf_congr,
    `IU862.Native.Iteration.Raw.maps_on_omega,
    `IU862.Native.Iteration.Raw.fixed_section_measure_limit,
    `IU862.Native.Iteration.Raw.grid_measure_limit,
    `IU862.Native.Iteration.Raw.sectionMass_graph,
    `IU862.Native.Iteration.Raw.sectionMass_read,
    `IU862.Native.Iteration.Raw.vSectionMass,
    `IU862.Native.Iteration.Raw.approxMassBank_read,
    `IU862.Native.Iteration.Raw.compact_product_identity,
    `IU862.Native.Iteration.Raw.vRawSpace,
    `IU862.Native.Iteration.Raw.dPositivePrefix,
    `IU862.Native.Iteration.Raw.positivePrefix_spec,
    `IU862.Native.Iteration.Raw.vPositivePrefix,
    `IU862.Native.Iteration.Raw.positivePrefixBank_read,
    `IU862.Native.Iteration.Raw.splice_restrict,
    `IU862.Native.Iteration.Raw.splice_zero_raw,
    `IU862.Native.Iteration.Raw.positive_root,
    `IU862.Native.Iteration.Raw.positivePrefix_witnesses,
    `IU862.Native.Iteration.Raw.one_row_eta,
    `IU862.Native.Iteration.Raw.append_represents,
    `IU862.Native.Iteration.Raw.restrict_raw_append,
    `IU862.Native.Iteration.Raw.rawLocalFull_of_section_product,
    `IU862.Native.Iteration.Raw.prefix_cover_from_section_laws]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
