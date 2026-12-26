import Lean
import IU862NativeGoodPrefixes

open Lean Elab Command
set_option pp.fullNames true
#print axioms IU862.Native.Iteration.countable_union_avoid
#print axioms IU862.Native.Iteration.countably_complete_of_ad
#print axioms IU862.Native.Iteration.dLiftTest
#print axioms IU862.Native.Iteration.liftTest_spec
#print axioms IU862.Native.Iteration.vLiftTest
#print axioms IU862.Native.Iteration.liftTest_is_pullback
#print axioms IU862.Native.Iteration.liftedTestBank_graph
#print axioms IU862.Native.Iteration.liftedTestBank_map
#print axioms IU862.Native.Iteration.full_of_prefix_cover
#print axioms IU862.Native.Iteration.finite_marginal_uniqueness_of_cover
#print axioms IU862.Native.Iteration.finite_marginal_uniqueness_of_ad_cover
#print axioms IU862.Native.Iteration.dGoodWord
#print axioms IU862.Native.Iteration.dExtendsGood
#print axioms IU862.Native.Iteration.prefixTest_spec
#print axioms IU862.Native.Iteration.vPrefixTest
#print axioms IU862.Native.Iteration.vStoredTest
#print axioms IU862.Native.Iteration.storedTest_succ
#print axioms IU862.Native.Iteration.goodTestBank_read
#print axioms IU862.Native.Iteration.goodTestBank_maps
#print axioms IU862.Native.Iteration.restrict_restrict
#print axioms IU862.Native.Iteration.restrict_zero
#print axioms IU862.Native.Iteration.nextWord_def
#print axioms IU862.Native.Iteration.nextWord_spec
#print axioms IU862.Native.Iteration.coded_branch_of_extension_tests
#print axioms IU862.Native.Iteration.full_prefix_cover_of_good_code
#print axioms IU862.Native.Iteration.restrict_append_lower
#print axioms IU862.Native.Iteration.prefixTest_full_of_local
#print axioms IU862.Native.Iteration.uniqueness_of_good_prefix_sections

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU862.Native.Iteration.countable_union_avoid,
    `IU862.Native.Iteration.countably_complete_of_ad,
    `IU862.Native.Iteration.dLiftTest,
    `IU862.Native.Iteration.liftTest_spec,
    `IU862.Native.Iteration.vLiftTest,
    `IU862.Native.Iteration.liftTest_is_pullback,
    `IU862.Native.Iteration.liftedTestBank_graph,
    `IU862.Native.Iteration.liftedTestBank_map,
    `IU862.Native.Iteration.full_of_prefix_cover,
    `IU862.Native.Iteration.finite_marginal_uniqueness_of_cover,
    `IU862.Native.Iteration.finite_marginal_uniqueness_of_ad_cover,
    `IU862.Native.Iteration.dGoodWord,
    `IU862.Native.Iteration.dExtendsGood,
    `IU862.Native.Iteration.prefixTest_spec,
    `IU862.Native.Iteration.vPrefixTest,
    `IU862.Native.Iteration.vStoredTest,
    `IU862.Native.Iteration.storedTest_succ,
    `IU862.Native.Iteration.goodTestBank_read,
    `IU862.Native.Iteration.goodTestBank_maps,
    `IU862.Native.Iteration.restrict_restrict,
    `IU862.Native.Iteration.restrict_zero,
    `IU862.Native.Iteration.nextWord_def,
    `IU862.Native.Iteration.nextWord_spec,
    `IU862.Native.Iteration.coded_branch_of_extension_tests,
    `IU862.Native.Iteration.full_prefix_cover_of_good_code,
    `IU862.Native.Iteration.restrict_append_lower,
    `IU862.Native.Iteration.prefixTest_full_of_local,
    `IU862.Native.Iteration.uniqueness_of_good_prefix_sections]
  for n in names do
    let some (.thmInfo v) := env.find? n
      | throwError "named audit expected a theorem: {n}"
    if v.value.hasSorry || v.type.hasSorry then
      throwError "named audit found sorry in {n}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := n ++ `kernelReplay }) with
    | .error _ => throwError "named kernel rejected proof term: {n}"
    | .ok _ => logInfo m!"named kernel proof-term check PASS: {n}"
