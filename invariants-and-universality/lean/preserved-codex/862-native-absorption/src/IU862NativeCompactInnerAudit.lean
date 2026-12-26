import Lean
import IU862NativeCompactInner

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Arithmetic.cut_left_scale_mono
#print axioms IU862.Native.Arithmetic.cut_rat_bounded_no_absorption
#print axioms IU862.Native.Arithmetic.cut_gap_reserve
#print axioms IU862.Native.Arithmetic.bounded_cut_cancel
#print axioms IU862.Native.Arithmetic.outer_split_full
#print axioms IU862.Native.Arithmetic.actual_measure_positive_closed_subset
#check IU862.Native.Arithmetic.actual_measure_positive_closed_subset
#check IU862.Native.Arithmetic.bounded_cut_cancel

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Arithmetic.cut_left_scale_mono,
    `IU862.Native.Arithmetic.cut_rat_bounded_no_absorption,
    `IU862.Native.Arithmetic.cut_gap_reserve,
    `IU862.Native.Arithmetic.bounded_cut_cancel,
    `IU862.Native.Arithmetic.outer_split_full,
    `IU862.Native.Arithmetic.actual_measure_positive_closed_subset]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
