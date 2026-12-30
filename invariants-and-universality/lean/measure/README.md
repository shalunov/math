# The σ-join (Theorem 11.7.2)

This source group checks [Theorem 11.7.2 at the pinned Edition VIII source revision](https://github.com/shalunov/math/blob/9b92d79662f813df13a0bc9833848e0cc3fb4f99/invariants-and-universality/Invariants-and-Universality.pdf#page=223), printed p. 206, source label [`geo:t:sigma`](https://github.com/shalunov/math/blob/9b92d79662f813df13a0bc9833848e0cc3fb4f99/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L846-L853). The corresponding Edition VII statement and proof are byte-identical.

For two arbitrary σ-algebras on the same underlying set and a finite positive countably additive base measure, the code proves the equivalence of outer-measure exhaustivity on the output algebra, countable additivity of all positive finitely additive extensions to the actual σ-join, and Banach weak compactness of that extension set. It also proves the actual-event stopped finite-block trace and exact generation from the relative completion and those blocks.

- `rawSigmaJoin_outer_exhaustive_iff_allCA`
- `rawSigmaJoin_outer_exhaustive_iff_banachWeakCompact`
- `rawSigmaJoin_allCA_iff_banachWeakCompact`
- `rawSigmaJoin_of_outer_exhaustive` (stopped-block trace and generation)

These names are in `InvariantsAndUniversality.MeasureGeometry`. Banach weak means the topology testing the entire continuous dual of the Stone continuous-dual space, not the weak-star topology. As in the book, the extension set is represented on the Stone space. The separate general signed variation-norm identification with abstract `ba` is not a declaration of this source group. For other numbered results, including Proposition 11.7.1 and Theorem 11.7.3, see the [complete proof index](../Recent-coverage.md).

From `invariants-and-universality/lean`, run `bash replay.sh measure` with stock Lean 4.35.0 and the committed Lake manifest (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). An exact existing compiled Mathlib can be supplied through `IU_MATHLIB_LEAN_PATH`; it must include the imported stock `ContinuousMapDense` module. No custom Mathlib files are distributed. The selected theorem axioms are `propext`, `Classical.choice`, and `Quot.sound`.
