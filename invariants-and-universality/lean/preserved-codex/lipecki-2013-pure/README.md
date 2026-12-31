# Lipecki's question after Theorem 12.11

Both implications hold for every finite positive countably additive base law, including nonatomic laws. This private package formalizes the [printed result](https://github.com/shalunov/math/blob/cc47a8e7ab68f356b21c8cac6a9b13d6f0162107/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L1045-L1056) and answers the [original question on page 49](https://www.impan.pl/shop/en/publication/transaction/download/product/88098#page=47). The source paper is [Dissertationes Mathematicae 493 (2013)](https://doi.org/10.4064/dm493-0-1).

## Results

Import `Lipecki2013.Answer`. The source signatures are in `receipts/Heads.txt`. The checked client prints theorem types, definitions and axiom dependencies in `receipts/Client.txt`.

- `after_theorem_12_11` takes an inclusion of sigma algebras on the original set Ω and a finite positive measure on the smaller one. Either a strict bound of 2^𝔠 on the number of non-countably additive extreme extensions or a bound of 𝔠 on all extremes forces every extension to be countably additive. `countable_additivity_iff` also proves the converse for the exceptional family.
- `pure_mass_and_singularity` constructs a cofinal sequence of finite tests and its measurable infinite-rank patch U for the actual sigma-join. Two IsGreatest assertions give the same maximum μ(U) over all extensions and over the extremes. If μ(U) is positive, the theorem exhibits a subfamily of exactly 2^𝔠 extreme extensions of maximum pure mass. The cardinality refers to this subfamily. No upper bound on all extreme extensions is asserted.
- `maximal_singular_family` proves pairwise separation by actual events and mutual singularity of the Stone measures of the pure components. `Separated.orthogonal` proves that every common positive minorant vanishes. `attain_common` gives one countably additive extreme on the complement used by every tag.
- `unique_pure_part` proves existence and uniqueness on the original sigma algebra. The pure component has no nonzero countably additive positive minorant, and its remainder is represented by a countably additive measure. The construction uses the greatest measure below the charge, obtained from the outer measure bounded by its event prices. For a positive charge the variation norm equals its value on Ω.

## Proof and dependencies

The type `OnAlgebra` uses the checked 2015 Family subtype of all finite positive event charges extending the given base. Extremality tests every two-term convex decomposition by equality of the charges on every event. The argument uses Lipecki2015.Affine for the exact Stone and convex-combination interfaces. The separate 2018 object was checked in the smoke client and is unnecessary for the final proof.

On the complement of U, restriction can only reduce hull counts almost everywhere. The finite-rank sigma-join theorem gives countable additivity there. On U, the book's full-hull disjoint sequence, cylinder construction and closed Stone tail supply a compact set above the entire base carrier for each Boolean tag. The book's compact-carrier maximizing extreme theorem produces an extreme lift supported there. Tail purity and the tagged events separate these lifts on the original sigma algebra. Pasting to the fixed complementary extension preserves extremality. The two maxima also include the zero-mass case.

The public source pin is cc47a8e7ab68f356b21c8cac6a9b13d6f0162107. Only five public donor files were needed, compiled in six isolated modules. Four pure-band files retain their full bodies. The MeasureSigmaJoin portions provide hull ranks and the base charge in two modules because the complete module imports an unavailable stock ContinuousMapDense object and overlaps the retained 2015 slice. `receipts/Ranges.tsv` gives one-based inclusive line numbers with -1 for EOF. The verifier checks each Git blob, the selected bodies and the import rewrites. These modules use the original declaration names. A single Lean environment should contain only one copy of each declaration.

The six successful donor compilations took 19.577 seconds combined. One earlier attempt at StoneCube exposed the missing base-charge definition and took 4.158 seconds. Adding the exact Base extract resolved it. No Mathlib, earlier private proof or full monograph closure was rebuilt. The scoped stock kernel replay covered ten new modules and the six donor modules. All 35 endpoint axiom reports list only propext, Classical.choice and Quot.sound.

## Reproduction

Use Lean 4.35.0 and the retained Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The default paths in `lean-local` match the checking environment. LEAN_BIN, MLROOT, WARM, W2015 and W2018 can point respectively to the toolchain bin directory, warm Mathlib directory, the directory containing Solution.olean and MeasureGeometry.olean, and the earlier two build directories. W2018 is only needed by Smoke.lean. The prior source-only package with Lipecki2015.Affine is commit 33a62ff0a2a661de96a6479473cdbe7c6305871a. The earlier archive digests appear in `receipts/Archives.sha256`. This package contains no compiled objects.

```bash
sha256sum --quiet -c SHA256SUMS
mkdir -p build/PureDonor build/Lipecki2013
./lean-local Smoke.lean
./lean-local PureDonor/MeasureSigmaJoin PureDonor/PrintedPureBandFullHull1173 \
  PureDonor/PrintedPureBandCylinder1173 PureDonor/Base \
  PureDonor/PrintedPureBandStoneCube1173 PureDonor/PrintedPureBandTailPurity1173
./lean-local Decomposition Events Upper Paste Extreme Tags Mass Cardinality Maximum Answer
./lean-local Client.lean
./lean-local checker
```

To compare sources locally, pass the pinned book's invariants-and-universality directory to `python3 verify-donors.py`.
