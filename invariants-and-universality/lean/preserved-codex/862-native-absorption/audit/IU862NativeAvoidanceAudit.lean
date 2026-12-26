import Lean
import IU862NativeAvoidance

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.pointFree_iff_no_singleton
#print axioms IU862.Native.dFirstIndex
#print axioms IU862.Native.range_first_index
#print axioms IU862.Native.numShiftedIndex
#print axioms IU862.Native.shifted_index_graph
#print axioms IU862.Native.shifted_index_on_range
#print axioms IU862.Native.shifted_index_off_range
#print axioms IU862.Native.avoids_finite_indices
#print axioms IU862.Native.initial_segment_small
#print axioms IU862.Native.free_omega_of_enumerated_concentration
#print axioms IU862.Native.avoids_enumerations_of_no_free_omega

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.pointFree_iff_no_singleton,
    `IU862.Native.dFirstIndex,
    `IU862.Native.range_first_index,
    `IU862.Native.numShiftedIndex,
    `IU862.Native.shifted_index_graph,
    `IU862.Native.shifted_index_on_range,
    `IU862.Native.shifted_index_off_range,
    `IU862.Native.avoids_finite_indices,
    `IU862.Native.initial_segment_small,
    `IU862.Native.free_omega_of_enumerated_concentration,
    `IU862.Native.avoids_enumerations_of_no_free_omega]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
