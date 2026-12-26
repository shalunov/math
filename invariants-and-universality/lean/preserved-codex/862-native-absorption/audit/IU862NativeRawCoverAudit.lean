import Lean
import IU862NativeRawCover

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Iteration.Raw.representative_bank_of_ad
#print axioms IU862.Native.Iteration.Raw.vCandidate
#print axioms IU862.Native.Iteration.Raw.candidate_in_class
#print axioms IU862.Native.Iteration.Raw.candidate_covers
#print axioms IU862.Native.Iteration.Raw.decode_graph
#print axioms IU862.Native.Iteration.Raw.decode_read
#print axioms IU862.Native.Iteration.Raw.vDecodePrefix
#print axioms IU862.Native.Iteration.Raw.decode_has_representatives
#print axioms IU862.Native.Iteration.Raw.matching_row_code
#print axioms IU862.Native.Iteration.Raw.leastRowVal_inside
#print axioms IU862.Native.Iteration.Raw.leastRowVal_spec
#print axioms IU862.Native.Iteration.Raw.encode_raw_prefix
#print axioms IU862.Native.Iteration.Raw.encode_raw_extension
#print axioms IU862.Native.Iteration.Raw.dLocalCode
#print axioms IU862.Native.Iteration.Raw.localCode_spec
#print axioms IU862.Native.Iteration.Raw.vLocalCode
#print axioms IU862.Native.Iteration.Raw.localCode_read
#print axioms IU862.Native.Iteration.Raw.good_word_iff_raw
#print axioms IU862.Native.Iteration.Raw.array_restrict_mem
#print axioms IU862.Native.Iteration.Raw.extends_word_iff_raw
#print axioms IU862.Native.Iteration.Raw.raw_branch_represents
#print axioms IU862.Native.Iteration.Raw.raw_branch_prefix
#print axioms IU862.Native.Iteration.Raw.decode_zero
#print axioms IU862.Native.Iteration.Raw.raw_closed_witness
#print axioms IU862.Native.Iteration.Raw.dRepresentsRows
#print axioms IU862.Native.Iteration.Raw.dGoodRaw
#print axioms IU862.Native.Iteration.Raw.dRawExtends
#print axioms IU862.Native.Iteration.Raw.raw_test_spec
#print axioms IU862.Native.Iteration.Raw.vRawTest
#print axioms IU862.Native.Iteration.Raw.restrict_self_maps
#print axioms IU862.Native.Iteration.Raw.raw_full_test_of_local
#print axioms IU862.Native.Iteration.Raw.vStoredRawTest
#print axioms IU862.Native.Iteration.Raw.storedRawTest_succ
#print axioms IU862.Native.Iteration.Raw.rawTestBank_read
#print axioms IU862.Native.Iteration.Raw.rawTestBank_maps
#print axioms IU862.Native.Iteration.Raw.cover_of_raw_compact_sections
#print axioms IU862.Native.Iteration.Raw.uniqueness_from_raw_compact_sections
#print axioms IU862.Native.Iteration.Raw.rowClosed_of_coded_negative
#print axioms IU862.Native.Iteration.Raw.uniqueness_from_raw_coded_compact

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Iteration.Raw.representative_bank_of_ad,
    `IU862.Native.Iteration.Raw.vCandidate,
    `IU862.Native.Iteration.Raw.candidate_in_class,
    `IU862.Native.Iteration.Raw.candidate_covers,
    `IU862.Native.Iteration.Raw.decode_graph,
    `IU862.Native.Iteration.Raw.decode_read,
    `IU862.Native.Iteration.Raw.vDecodePrefix,
    `IU862.Native.Iteration.Raw.decode_has_representatives,
    `IU862.Native.Iteration.Raw.matching_row_code,
    `IU862.Native.Iteration.Raw.leastRowVal_inside,
    `IU862.Native.Iteration.Raw.leastRowVal_spec,
    `IU862.Native.Iteration.Raw.encode_raw_prefix,
    `IU862.Native.Iteration.Raw.encode_raw_extension,
    `IU862.Native.Iteration.Raw.dLocalCode,
    `IU862.Native.Iteration.Raw.localCode_spec,
    `IU862.Native.Iteration.Raw.vLocalCode,
    `IU862.Native.Iteration.Raw.localCode_read,
    `IU862.Native.Iteration.Raw.good_word_iff_raw,
    `IU862.Native.Iteration.Raw.array_restrict_mem,
    `IU862.Native.Iteration.Raw.extends_word_iff_raw,
    `IU862.Native.Iteration.Raw.raw_branch_represents,
    `IU862.Native.Iteration.Raw.raw_branch_prefix,
    `IU862.Native.Iteration.Raw.decode_zero,
    `IU862.Native.Iteration.Raw.raw_closed_witness,
    `IU862.Native.Iteration.Raw.dRepresentsRows,
    `IU862.Native.Iteration.Raw.dGoodRaw,
    `IU862.Native.Iteration.Raw.dRawExtends,
    `IU862.Native.Iteration.Raw.raw_test_spec,
    `IU862.Native.Iteration.Raw.vRawTest,
    `IU862.Native.Iteration.Raw.restrict_self_maps,
    `IU862.Native.Iteration.Raw.raw_full_test_of_local,
    `IU862.Native.Iteration.Raw.vStoredRawTest,
    `IU862.Native.Iteration.Raw.storedRawTest_succ,
    `IU862.Native.Iteration.Raw.rawTestBank_read,
    `IU862.Native.Iteration.Raw.rawTestBank_maps,
    `IU862.Native.Iteration.Raw.cover_of_raw_compact_sections,
    `IU862.Native.Iteration.Raw.uniqueness_from_raw_compact_sections,
    `IU862.Native.Iteration.Raw.rowClosed_of_coded_negative,
    `IU862.Native.Iteration.Raw.uniqueness_from_raw_coded_compact]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
