import Lean
import IU862NativeUniformFromRawDiagonal

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Arithmetic.rawPullRelation_spec
#print axioms IU862.Native.Arithmetic.rawPullRelation_sub
#print axioms IU862.Native.Arithmetic.rawPullRelation_pair
#print axioms IU862.Native.Arithmetic.degreesIn_spec
#print axioms IU862.Native.Arithmetic.degreesIn_full
#print axioms IU862.Native.Arithmetic.native_uniform_sections_from_diagonal
#print axioms IU862.Native.Arithmetic.absorption_binary_of_native_diagonal

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Arithmetic.rawPullRelation_spec,
    `IU862.Native.Arithmetic.rawPullRelation_sub,
    `IU862.Native.Arithmetic.rawPullRelation_pair,
    `IU862.Native.Arithmetic.degreesIn_spec,
    `IU862.Native.Arithmetic.degreesIn_full,
    `IU862.Native.Arithmetic.native_uniform_sections_from_diagonal,
    `IU862.Native.Arithmetic.absorption_binary_of_native_diagonal]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
