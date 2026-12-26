import Lean
import IU862NativeAbsorption

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.prodObj_spec
#print axioms IU862.Native.pair_mem
#print axioms IU862.Native.first_mem
#print axioms IU862.Native.second_mem
#print axioms IU862.Native.tensor_exists
#print axioms IU862.Native.tensor_big
#print axioms IU862.Native.tensor_first
#print axioms IU862.Native.tensor_second
#print axioms IU862.Native.join_degree_spec
#print axioms IU862.Native.vJoinDegree
#print axioms IU862.Native.pair_graph
#print axioms IU862.Native.internal_forward_test
#print axioms IU862.Native.pair_projects
#print axioms IU862.Native.enumeration_avoid_of_commutes
#print axioms IU862.Native.dLowerHits
#print axioms IU862.Native.lower_miss
#print axioms IU862.Native.reverse_strict_of_enumeration_avoidance
#print axioms IU862.Native.tensor_map_first
#print axioms IU862.Native.absorption_iff_of_sections_and_avoidance

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.prodObj_spec,
    `IU862.Native.pair_mem,
    `IU862.Native.first_mem,
    `IU862.Native.second_mem,
    `IU862.Native.tensor_exists,
    `IU862.Native.tensor_big,
    `IU862.Native.tensor_first,
    `IU862.Native.tensor_second,
    `IU862.Native.join_degree_spec,
    `IU862.Native.vJoinDegree,
    `IU862.Native.pair_graph,
    `IU862.Native.internal_forward_test,
    `IU862.Native.pair_projects,
    `IU862.Native.enumeration_avoid_of_commutes,
    `IU862.Native.dLowerHits,
    `IU862.Native.lower_miss,
    `IU862.Native.reverse_strict_of_enumeration_avoidance,
    `IU862.Native.tensor_map_first,
    `IU862.Native.absorption_iff_of_sections_and_avoidance]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
