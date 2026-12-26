import Lean
import IU862NativeShiftedSlice
open Lean Elab Command
#print axioms IU862.Native.Iteration.Raw.shiftedRowLaws_graph
#print axioms IU862.Native.Iteration.Raw.shiftedRowLaws_read
#print axioms IU862.Native.Iteration.Raw.shiftedRowCylinderMeasures
#print axioms IU862.Native.Iteration.Raw.fnTailBit
#print axioms IU862.Native.Iteration.Raw.tailTape_bit
#print axioms IU862.Native.Iteration.Raw.tailTape_paired
#print axioms IU862.Native.Iteration.Raw.tailRowMatch_iff
#print axioms IU862.Native.Iteration.Raw.tailRowMatch_eq_rowEvent
#print axioms IU862.Native.Iteration.Raw.tapePrefix_head_tail
#print axioms IU862.Native.Iteration.Raw.fold_head_tail
#print axioms IU862.Native.Iteration.Raw.tailRowWeights_read
#print axioms IU862.Native.Iteration.Raw.tailRowWeights_maps
#print axioms IU862.Native.Iteration.Raw.prefixWeight_head_tail
run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Iteration.Raw.shiftedRowLaws_graph, `IU862.Native.Iteration.Raw.shiftedRowLaws_read, `IU862.Native.Iteration.Raw.shiftedRowCylinderMeasures, `IU862.Native.Iteration.Raw.fnTailBit, `IU862.Native.Iteration.Raw.tailTape_bit, `IU862.Native.Iteration.Raw.tailTape_paired, `IU862.Native.Iteration.Raw.tailRowMatch_iff, `IU862.Native.Iteration.Raw.tailRowMatch_eq_rowEvent, `IU862.Native.Iteration.Raw.tapePrefix_head_tail, `IU862.Native.Iteration.Raw.fold_head_tail, `IU862.Native.Iteration.Raw.tailRowWeights_read, `IU862.Native.Iteration.Raw.tailRowWeights_maps, `IU862.Native.Iteration.Raw.prefixWeight_head_tail]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
