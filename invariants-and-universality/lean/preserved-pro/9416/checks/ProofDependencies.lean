import Printed
import Lean.Elab.Command

open Lean Elab Command
open InvariantsUniversality.SmoothFiber9416
open InvariantsUniversality.SmoothFiber9416.SharpUpper
open InvariantsUniversality.SmoothFiber9416.SteiferActualColumns
open InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Follow constants in proof bodies, recording a shortest path to each.
The stop list contains the outside libraries. This runs after the proof is built. -/
private def proofPaths (env : Environment) (start : Name) : NameMap Name := Id.run do
  let mut seen : NameMap Name := ({} : NameMap Name).insert start start
  let mut q := #[start]
  let mut i := 0
  while h : i < q.size do
    let n := q[i]
    i := i+1
    let some info := env.checked.get.find? n | continue
    let some value := info.value? (allowOpaque := true) | continue
    for t in value.getUsedConstants do
      if seen.contains t then continue
      seen := seen.insert t n
      let some idx := env.getModuleIdxFor? t | continue
      let mod := env.header.moduleNames[idx.toNat]!
      if !([ `Mathlib, `Lean, `Init, `Batteries, `Std ].any (·.isPrefixOf mod)) then
        q := q.push t
  return seen

run_cmd do
  let start := ``printed_countable_base_smooth_fiber_counterexample_original_raw
  let paths := proofPaths (← getEnv) start
  for t in [``rawWeakFreeTwoTape_hits_every_actual_turing_degree,
            ``rawWeakFreeTwoTape_is_actual_turing_hom,
            ``rawTagged9416Fibre_both_natural_reductions_actual,
            ``actualArithmeticEquivalence_equivalence, ``actualArithmeticEquivalence_borel,
            ``actualArithmeticEquivalence_classes_countable, ``actualCBER_to_binary_F2_from_literal_LN,
            ``reconstructedRawTagged_nativeBorelRealConstantOnOrdinaryCone,
            ``actualFreeTwoToArithmetic_on_every_native_cone, ``actual_reflection,
            ``JumpCode.State.continuous_tests, ``JumpCode.pool,
            ``actualBorelBinaryDeterminacy_from_pinned_Manthe, ``GaleStewartGame.borel_determinacy,
            ``actualSteiferNativeRangeCofinality_from_actualDecoder, ``actualSteiferLogicalChart_large_goodSet,
            ``actualSteiferTaggedChildOracleSmallExceptionalLocus, ``actualSteiferBorelThirtyTwoContraction,
            ``twoRecordDecoder_recursiveIn_actual, ``physicalLogicalDisplacedFlip_sameDegree,
            ``physicalLogicalShuffle_sameDegree] do
    let mut c := t
    let mut names := [toString t]
    while c != start do
      let some parent := paths.find? c | throwError "No proof term path to {c}"
      c := parent
      names := toString c :: names
    logInfo (String.intercalate " -> " names)
