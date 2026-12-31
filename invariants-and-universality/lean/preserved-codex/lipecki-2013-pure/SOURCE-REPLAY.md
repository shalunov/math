# Source replay and scope

The checked supplement formalizes the monograph's unnumbered [Pure parts](https://shalunov.github.io/math/book/?label=geo%3Aq%3Apure) application to the question following Lipecki (2013), Theorem 12.11, p. 49. For a finite countably additive base law on included σ-algebras, a strict bound of 2^𝔠 on the number of non-countably additive extreme extensions, or a bound of 𝔠 on all extremes, implies countable additivity of every extension. On the σ-join, the measurable infinite-rank patch U has the same maximum pure-part mass μ(U) among all extensions and among extreme extensions. If μ(U)>0, there exists a subfamily of exactly 2^𝔠 extremes with maximal pure-part mass whose pure parts are pairwise singular, using one common countably additive extreme outside U. The cardinality is that of the constructed subfamily, not an upper bound on all extremes. The package also proves existence and uniqueness of the pure component on the original σ-algebra. No numbered coverage is added. Exact theorem heads: `Lipecki2013.after_theorem_12_11`, `pure_mass_and_singularity`, `maximal_singular_family`, `unique_pure_part`, `attain_common`.

The printed correspondence was checked directly against the [pinned source](https://github.com/shalunov/math/blob/cc47a8e7ab68f356b21c8cac6a9b13d6f0162107/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L1045-L1057). The producer records the original question from [Lipecki's memoir](https://doi.org/10.4064/dm493-0-1); the independent publication review did not retrieve its full text, so the separately verified claim is correspondence to the printed monograph.

Producer commit `be227e079a1828dd3f273716921c50c050eab154`; source archive SHA-256 `537d1740a2e781d7798a7f0e88db0acb06f10a411fe0ad43e2439f363301a9d6`, manifest SHA-256 `fc76fa3814a6989cba405dbecbe5feb5d3c7d5cdf60aa9d602fc3b0850323290`. All 35 original manifest entries were independently verified. All five public donor Git blob identities and six extracted source modules matched after documented import adjustments only. All 14 recorded prior Lipecki2015 retained object identities matched the earlier source package receipts, including `Lipecki2015.Affine.olean` (`ddd17d7c82f38618f37de5e78cf369aa8d0dd22e52cb44b394816a8ea7156f36`). The original recorded checks cover 10 new application and six donor modules (scoped kernel replay exit zero) and 35 stock-only axiom reports. These are original retained receipts, not an independent new Lean run. No compiled objects are distributed.

Reproduction requires already compiled Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Solution.olean` and `MeasureGeometry.olean`, and the exact compiled [2015 predecessor](../lipecki-2015-weight/SOURCE-REPLAY.md). The [2018 superatomic package](../lipecki-superatomic/SOURCE-REPLAY.md) is used only by the smoke client. Provide `LEAN_BIN`, `MLROOT`, `WARM`, `W2015`, `W2018` as described in the README; use the exact receipts for retained object checks. Run from this package:

```bash
sha256sum -c SHA256SUMS
mkdir -p build/PureDonor build/Lipecki2013
bash lean-local Smoke.lean
bash lean-local PureDonor/MeasureSigmaJoin PureDonor/PrintedPureBandFullHull1173 PureDonor/PrintedPureBandCylinder1173 PureDonor/Base PureDonor/PrintedPureBandStoneCube1173 PureDonor/PrintedPureBandTailPurity1173
bash lean-local Decomposition Events Upper Paste Extreme Tags Mass Cardinality Maximum Answer
bash lean-local Client.lean
bash lean-local checker
```

The launcher needs the preexisting compiled dependency closure; it does not rebuild earlier proofs or Mathlib. The donor verifier checks exact source identities and documented slices using a pinned public checkout; do not import both isolated and unsliced versions of the same declarations in one environment.
