import Lean
import IU862NativeIterationMarginal

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Iteration.mapSpace_spec
#print axioms IU862.Native.Iteration.emit_mem
#print axioms IU862.Native.Iteration.advance_mem
#print axioms IU862.Native.Iteration.vEmit
#print axioms IU862.Native.Iteration.vAdvance
#print axioms IU862.Native.Iteration.dMaps
#print axioms IU862.Native.Iteration.dTrace
#print axioms IU862.Native.Iteration.trace_exists
#print axioms IU862.Native.Iteration.traces_agree
#print axioms IU862.Native.Iteration.state_of_trace
#print axioms IU862.Native.Iteration.vState
#print axioms IU862.Native.Iteration.state_mem
#print axioms IU862.Native.Iteration.state_zero
#print axioms IU862.Native.Iteration.state_succ
#print axioms IU862.Native.Iteration.internal_graph_spec
#print axioms IU862.Native.Iteration.prefix_graph
#print axioms IU862.Native.Iteration.state_run_graph
#print axioms IU862.Native.Iteration.maps_of_graph
#print axioms IU862.Native.Iteration.prefix_mem
#print axioms IU862.Native.Iteration.prefix_read
#print axioms IU862.Native.Iteration.prefix_restrict
#print axioms IU862.Native.Iteration.coded_run
#print axioms IU862.Native.Iteration.vPrefix
#print axioms IU862.Native.Iteration.succ_mem_iff
#print axioms IU862.Native.Iteration.nat_sub_omega
#print axioms IU862.Native.Iteration.vAppValue
#print axioms IU862.Native.Iteration.append_graph
#print axioms IU862.Native.Iteration.vAppend
#print axioms IU862.Native.Iteration.append_mem
#print axioms IU862.Native.Iteration.prefix_append
#print axioms IU862.Native.Iteration.vPrefixState
#print axioms IU862.Native.Iteration.prefixState_map
#print axioms IU862.Native.Iteration.push_inv_big
#print axioms IU862.Native.Iteration.app_map
#print axioms IU862.Native.Iteration.extend_law_exists
#print axioms IU862.Native.Iteration.pullD
#print axioms IU862.Native.Iteration.extended_test
#print axioms IU862.Native.Iteration.stage_prefix_test
#print axioms IU862.Native.Iteration.pair_stage_test
#print axioms IU862.Native.Iteration.successor_stage
#print axioms IU862.Native.Iteration.dirac_exists
#print axioms IU862.Native.Iteration.dirac_big
#print axioms IU862.Native.Iteration.empty_array
#print axioms IU862.Native.Iteration.prefix_zero
#print axioms IU862.Native.Iteration.initial_stage
#print axioms IU862.Native.Iteration.prefixOnly_map
#print axioms IU862.Native.Iteration.stage_gives_prefix_law
#print axioms IU862.Native.Iteration.dSub
#print axioms IU862.Native.Iteration.dMapsVar
#print axioms IU862.Native.Iteration.vArrays
#print axioms IU862.Native.Iteration.vProdObj
#print axioms IU862.Native.Iteration.dBigVar
#print axioms IU862.Native.Iteration.dMarginalTest
#print axioms IU862.Native.Iteration.marginal_spec
#print axioms IU862.Native.Iteration.vMarginal
#print axioms IU862.Native.Iteration.marginal_canonical
#print axioms IU862.Native.Iteration.marginal_is_ultra
#print axioms IU862.Native.Iteration.dStageFormula
#print axioms IU862.Native.Iteration.stage_formula_of_stage
#print axioms IU862.Native.Iteration.has_stage_of_formula
#print axioms IU862.Native.Iteration.every_internal_stage
#print axioms IU862.Native.Iteration.actual_finite_marginals
#print axioms IU862.Native.Iteration.restrict_graph
#print axioms IU862.Native.Iteration.vRestrict
#print axioms IU862.Native.Iteration.nat_sub_of_le
#print axioms IU862.Native.Iteration.restrict_prefix_object
#print axioms IU862.Native.Iteration.prefixRestriction_map
#print axioms IU862.Native.Iteration.marginal_restriction
#print axioms IU862.Native.Iteration.marginal_bank_graph
#print axioms IU862.Native.Iteration.full_outcome_map
#print axioms IU862.Native.Iteration.actual_countable_pushforward

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Iteration.mapSpace_spec,
    `IU862.Native.Iteration.emit_mem,
    `IU862.Native.Iteration.advance_mem,
    `IU862.Native.Iteration.vEmit,
    `IU862.Native.Iteration.vAdvance,
    `IU862.Native.Iteration.dMaps,
    `IU862.Native.Iteration.dTrace,
    `IU862.Native.Iteration.trace_exists,
    `IU862.Native.Iteration.traces_agree,
    `IU862.Native.Iteration.state_of_trace,
    `IU862.Native.Iteration.vState,
    `IU862.Native.Iteration.state_mem,
    `IU862.Native.Iteration.state_zero,
    `IU862.Native.Iteration.state_succ,
    `IU862.Native.Iteration.internal_graph_spec,
    `IU862.Native.Iteration.prefix_graph,
    `IU862.Native.Iteration.state_run_graph,
    `IU862.Native.Iteration.maps_of_graph,
    `IU862.Native.Iteration.prefix_mem,
    `IU862.Native.Iteration.prefix_read,
    `IU862.Native.Iteration.prefix_restrict,
    `IU862.Native.Iteration.coded_run,
    `IU862.Native.Iteration.vPrefix,
    `IU862.Native.Iteration.succ_mem_iff,
    `IU862.Native.Iteration.nat_sub_omega,
    `IU862.Native.Iteration.vAppValue,
    `IU862.Native.Iteration.append_graph,
    `IU862.Native.Iteration.vAppend,
    `IU862.Native.Iteration.append_mem,
    `IU862.Native.Iteration.prefix_append,
    `IU862.Native.Iteration.vPrefixState,
    `IU862.Native.Iteration.prefixState_map,
    `IU862.Native.Iteration.push_inv_big,
    `IU862.Native.Iteration.app_map,
    `IU862.Native.Iteration.extend_law_exists,
    `IU862.Native.Iteration.pullD,
    `IU862.Native.Iteration.extended_test,
    `IU862.Native.Iteration.stage_prefix_test,
    `IU862.Native.Iteration.pair_stage_test,
    `IU862.Native.Iteration.successor_stage,
    `IU862.Native.Iteration.dirac_exists,
    `IU862.Native.Iteration.dirac_big,
    `IU862.Native.Iteration.empty_array,
    `IU862.Native.Iteration.prefix_zero,
    `IU862.Native.Iteration.initial_stage,
    `IU862.Native.Iteration.prefixOnly_map,
    `IU862.Native.Iteration.stage_gives_prefix_law,
    `IU862.Native.Iteration.dSub,
    `IU862.Native.Iteration.dMapsVar,
    `IU862.Native.Iteration.vArrays,
    `IU862.Native.Iteration.vProdObj,
    `IU862.Native.Iteration.dBigVar,
    `IU862.Native.Iteration.dMarginalTest,
    `IU862.Native.Iteration.marginal_spec,
    `IU862.Native.Iteration.vMarginal,
    `IU862.Native.Iteration.marginal_canonical,
    `IU862.Native.Iteration.marginal_is_ultra,
    `IU862.Native.Iteration.dStageFormula,
    `IU862.Native.Iteration.stage_formula_of_stage,
    `IU862.Native.Iteration.has_stage_of_formula,
    `IU862.Native.Iteration.every_internal_stage,
    `IU862.Native.Iteration.actual_finite_marginals,
    `IU862.Native.Iteration.restrict_graph,
    `IU862.Native.Iteration.vRestrict,
    `IU862.Native.Iteration.nat_sub_of_le,
    `IU862.Native.Iteration.restrict_prefix_object,
    `IU862.Native.Iteration.prefixRestriction_map,
    `IU862.Native.Iteration.marginal_restriction,
    `IU862.Native.Iteration.marginal_bank_graph,
    `IU862.Native.Iteration.full_outcome_map,
    `IU862.Native.Iteration.actual_countable_pushforward]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
