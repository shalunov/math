import IU921Printed

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    IO.println s!"module\t{m}"
  for n in [``InvariantsUniversality.OrbitCompact.Classifiable,
      ``InvariantsUniversality.OrbitCompact.ranges_to_structures,
      ``InvariantsUniversality.OrbitCompact.invariant_compact_decomposition,
      ``InvariantsUniversality.BorelCategory.measurableSet_largeParameters,
      ``InvariantsUniversality.RowPermutation.Ω,
      ``InvariantsUniversality.RowPermutation.μ,
      ``InvariantsUniversality.RowCore.Listed,
      ``InvariantsUniversality.RowCore.Listed.regular,
      ``InvariantsUniversality.RowCore.BitChanges,
      ``InvariantsUniversality.RowCore.prob_bit_capture,
      ``InvariantsUniversality.RowCore.cat_bit_capture,
      ``InvariantsUniversality.TypicalConstantSelection.Baire,
      ``InvariantsUniversality.TypicalConstantSelection.Labels,
      ``InvariantsUniversality.TypicalConstantSelection.LightfaceDelta11,
      ``InvariantsUniversality.TypicalConstantSelection.Hyperarithmetic,
      ``InvariantsUniversality.TypicalConstantSelection.selection_of_labels,
      ``InvariantsUniversality.TypicalConstantSelection.printed_9_2_1] do
    let some i := env.getModuleIdxFor? n | throwError "No module found for {n}"
    IO.println s!"owner\t{n}\t{env.header.moduleNames[i.toNat]!}"
