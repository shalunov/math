# Corollary 4.10.3 · conditional join

The checked conclusion is `IU4103.targetOfTowerInputs`. The original `IU4103.target` is unchanged. The file does not declare `IU4103.simultaneousAttainment`. The older README and manifest describe the earlier 21-module input only.

[Printed setting and corollary](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/transfinite.tex#L2128-L2282) · [finite-cap induction](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/prologue.tex#L204-L279)

The underlying model is an arbitrary type with a membership relation satisfying the supplied internal ZF and AD axioms. Its natural numbers need not be externally standard. Each constructed table, graph, strategy application, real, and payoff set lives in that model. The initial external source is `IU4102.lean`, 6827 bytes, SHA-256 `a85012e73828479b19f44b5d47f043a1c5eb90c3e3262c5cfc68e53e7e1c01c3`. All imports ultimately use Init. The build uses Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. No Mathlib dependency is needed.

## What is proved

* `IU4103.optimalTable` constructs the membership-formula table for all capped systems at once. `criterion`, `recipe`, `buildTable`, `recipeUnique`, and `stageInduction` implement the internal recursion. Its rows contain one vector and use no arbitrary selected witness. Truncation and last-block deletion use a common ordinal scale. The proof of admissibility handles an allowed maximum, the eventual cap on a small observed target without a maximum, and the reachable-target case separately.
* `IU4103.optimalVector` and `IU4103.simultaneousMinimum` use only row monotonicity beyond the original first-arm data. One admissible vector realizes the least residual for every internal subset of θ, with leastness in `IU4102.le`. The construction uses no finite-cap premises at the interface. It does not require θ or the conditioning sets to be countable.
* `IU4103.countableWORealsOfAD` proves the exact implication from ZF, omega and AD, with no geometric input. `cantWellOrder` diagonalizes over strategies with a side bit in the least ordinal admitting an injection of the internal power set of ω. At each rank it selects the least unused opponent code by the same internal well-order. `enumerateNodes` codes finite histories with a move. In the splitting game a natural codes a common finite stem followed by a binary fork. The next player selects the new bit. One target must agree with every chosen prefix. `splittingInjection` produces an internal graph with a uniform bound on the input prefix needed for each output prefix. For the other player, `blockedExists` proves that every target encounters a legal block. At the recorded history and stem, a first differing bit would give an accepted fork for one of two distinct targets. `countableByBlocks` takes the least such code.
* `countableTargetsOfEither` uses the earlier coding of just the distinct exceptional observed sets. `simultaneousOfTowerInputs` constructs a single K from the optimizing vector before quantifying over U or any classes. The classwise injections are asserted individually.

## Ordinal endpoint correction

The earlier helper `covers` allowed arbitrary sets q. Its predicate `endpoint a q` supplies an ordinal *length* but does not require the cut q to be an ordinal. Even `sub q v` for ordinal v gives no such implication. For instance at a = ω·4, the nonordinal set q = ω ∪ {ω·2} leaves a complement of order type ω·3. Removing any ordinal r in q leaves order type either ω·4 or ω·2. This satisfies the earlier predicate for an unintended cut. The previous source remains unchanged. The new `coversOrd` adds `ord q` in the helper only. `beforeCut` proves precisely this when deriving optimality. The printed target still ranges over all U, all competing admissible vectors, and all classes. The stronger helper with arbitrary nonordinal cuts is not claimed.

## Inputs still needed from the shared tower proof

The following is the exact argument of `targetOfTowerInputs` with the ambient type and instance implicit.

```lean
ZF V → ∀ w a L C E Q : V, omega w → AD w → ord a →
  ¬ void a → emb (el a) (el w) → ladder w a L → tower w a L C E Q →
  rowMono Q a ∧ ∃ P, PrefixGeometry Q a P
```

The first conjunct is the needed specialization of the separately owned `IU4102.tower.monotone`. Its source and proof are absent here. The second requires a genuine internal prefix family with the indicated top and forward interval embeddings. Neither proof is assumed as an axiom or recreated. Their exact consumers are in `IU4103Projection.lean`, `IU4103Interval.lean`, and `IU4103Join.lean`.

```lean
def rowMono (Q a : V) := ∀ d e, le d e → le e a → emb (row Q d) (row Q e)
structure PrefixGeometry (Q a P : V) : Prop where
  family : fam P (el a)
  refl : ∀ i, i ∈ a → ∀ x, row Q a x → rel P i x x
  symm : ∀ i, i ∈ a → ∀ x y, rel P i x y → rel P i y x
  trans : ∀ i, i ∈ a → ∀ x y z, rel P i x y → rel P i y z → rel P i x z
  top : ∀ x y, row Q a x → row Q a y → meet P a x y → x = y
  forward : ∀ u v d, ord u → ord v → sub u a → sub v a → ¬ sub v u → tail u v d →
    ∀ A, cls (row Q a) (meet P u) A → emb (cls (el A) (meet P v)) (row Q d)

```

## Evidence

`manifest.sha256`, `source.sha256`, `original.log` and `modules.txt` are the unchanged previous input and receipts. `delta-source.sha256`, `delta-modules.txt`, `IU4103DeltaAudit.lean`, and `final-delta.log` bind the new 32 modules including the audit, with 211 theorem checks and 345 named axiom checks. `verify-results.py` checks the logged names and exact standard-only axiom lists against the source. `results.txt` gives the outcome. The newly run compiler and kernel loop covered the new modules only. The fresh kernel command included the full transitive import closure, followed by a separate strict import in a new compiler process.

The complete package can be checked using `sha256sum -c release.sha256` and `python3 verify-results.py`. For a clean independent build with the pinned toolchain, `bash check.sh` compiles the original dependency set first, and `bash check-delta.sh` compiles and checks this delta. Both scripts print to standard output. Preserve the original log files.
