import Lean
import IU862NativeNoFree

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.tailBits_inside
#print axioms IU862.Native.tailFlip_def
#print axioms IU862.Native.tailFlip_bit
#print axioms IU862.Native.tailFlip_invol
#print axioms IU862.Native.tailFlip_agree
#print axioms IU862.Native.tailFlip_agree_start
#print axioms IU862.Native.extension_in_open
#print axioms IU862.Native.tail_extension_exists
#print axioms IU862.Native.dTailExtension
#print axioms IU862.Native.tailStep_def
#print axioms IU862.Native.tailStep_spec
#print axioms IU862.Native.meet_bank_with_tail_flip
#print axioms IU862.Native.first_bit_one
#print axioms IU862.Native.tailFlip_mem_iff
#print axioms IU862.Native.big_nonmember_of_nonfull
#print axioms IU862.Native.tailFlip_reverses_ultra
#print axioms IU862.Native.omega_indicator_total
#print axioms IU862.Native.no_free_omega_of_ad
#print axioms IU862.Native.printed_reverse_strict_of_ad
#print axioms IU862.Native.absorption_iff_of_sections

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.tailBits_inside,
    `IU862.Native.tailFlip_def,
    `IU862.Native.tailFlip_bit,
    `IU862.Native.tailFlip_invol,
    `IU862.Native.tailFlip_agree,
    `IU862.Native.tailFlip_agree_start,
    `IU862.Native.extension_in_open,
    `IU862.Native.tail_extension_exists,
    `IU862.Native.dTailExtension,
    `IU862.Native.tailStep_def,
    `IU862.Native.tailStep_spec,
    `IU862.Native.meet_bank_with_tail_flip,
    `IU862.Native.first_bit_one,
    `IU862.Native.tailFlip_mem_iff,
    `IU862.Native.big_nonmember_of_nonfull,
    `IU862.Native.tailFlip_reverses_ultra,
    `IU862.Native.omega_indicator_total,
    `IU862.Native.no_free_omega_of_ad,
    `IU862.Native.printed_reverse_strict_of_ad,
    `IU862.Native.absorption_iff_of_sections]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
