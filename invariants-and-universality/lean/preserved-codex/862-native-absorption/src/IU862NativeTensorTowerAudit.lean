import Lean
import IU862NativeTensorCoherence

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Iteration.dTensorNextTest
#print axioms IU862.Native.Iteration.tensorNext_spec
#print axioms IU862.Native.Iteration.vTensorNext
#print axioms IU862.Native.Iteration.tensorNext_eq_of_extend
#print axioms IU862.Native.Iteration.tensorNext_ultra
#print axioms IU862.Native.Iteration.tensorStart_ultra
#print axioms IU862.Native.Iteration.finiteArray_bound
#print axioms IU862.Native.Iteration.tensorLawSpace_of_sub
#print axioms IU862.Native.Iteration.tensorStart_bound
#print axioms IU862.Native.Iteration.tensorNext_bound
#print axioms IU862.Native.Iteration.dTensorUltra
#print axioms IU862.Native.Iteration.dTensorTrace
#print axioms IU862.Native.Iteration.tensorTrace_exists
#print axioms IU862.Native.Iteration.tensorTraces_agree
#print axioms IU862.Native.Iteration.tensorState_of_trace
#print axioms IU862.Native.Iteration.vTensorState
#print axioms IU862.Native.Iteration.tensorState_bound
#print axioms IU862.Native.Iteration.tensorState_zero
#print axioms IU862.Native.Iteration.tensorState_succ
#print axioms IU862.Native.Iteration.tensorState_ultra
#print axioms IU862.Native.Iteration.tensorState_extends
#print axioms IU862.Native.Iteration.tensorRoster_graph
#print axioms IU862.Native.Iteration.tensorRoster_maps
#print axioms IU862.Native.Iteration.tensorRoster_read
#print axioms IU862.Native.Iteration.dTensorRestricts
#print axioms IU862.Native.Iteration.restrict_array_self
#print axioms IU862.Native.Iteration.tensorRestricts_self
#print axioms IU862.Native.Iteration.tensorRestricts_step
#print axioms IU862.Native.Iteration.tensorRestricts_all
#print axioms IU862.Native.Iteration.tensorState_push
#print axioms IU862.Native.Iteration.actual_finite_tensor_roster
#check IU862.Native.Iteration.actual_finite_tensor_roster

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Iteration.dTensorNextTest,
    `IU862.Native.Iteration.tensorNext_spec,
    `IU862.Native.Iteration.vTensorNext,
    `IU862.Native.Iteration.tensorNext_eq_of_extend,
    `IU862.Native.Iteration.tensorNext_ultra,
    `IU862.Native.Iteration.tensorStart_ultra,
    `IU862.Native.Iteration.finiteArray_bound,
    `IU862.Native.Iteration.tensorLawSpace_of_sub,
    `IU862.Native.Iteration.tensorStart_bound,
    `IU862.Native.Iteration.tensorNext_bound,
    `IU862.Native.Iteration.dTensorUltra,
    `IU862.Native.Iteration.dTensorTrace,
    `IU862.Native.Iteration.tensorTrace_exists,
    `IU862.Native.Iteration.tensorTraces_agree,
    `IU862.Native.Iteration.tensorState_of_trace,
    `IU862.Native.Iteration.vTensorState,
    `IU862.Native.Iteration.tensorState_bound,
    `IU862.Native.Iteration.tensorState_zero,
    `IU862.Native.Iteration.tensorState_succ,
    `IU862.Native.Iteration.tensorState_ultra,
    `IU862.Native.Iteration.tensorState_extends,
    `IU862.Native.Iteration.tensorRoster_graph,
    `IU862.Native.Iteration.tensorRoster_maps,
    `IU862.Native.Iteration.tensorRoster_read,
    `IU862.Native.Iteration.dTensorRestricts,
    `IU862.Native.Iteration.restrict_array_self,
    `IU862.Native.Iteration.tensorRestricts_self,
    `IU862.Native.Iteration.tensorRestricts_step,
    `IU862.Native.Iteration.tensorRestricts_all,
    `IU862.Native.Iteration.tensorState_push,
    `IU862.Native.Iteration.actual_finite_tensor_roster]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
