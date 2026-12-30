# FirstJump.Scalar.Internal

Private review package for the scalar argument in the overnight first-jump proof. Import `FirstJump.Scalar.Internal`. The module prefix and namespace are both `FirstJump.Scalar.Internal`. The receiving client is `FirstJump.Scalar.Internal.Receipt`.

## Scope and provenance

The pinned private input is the moving-scalars subsection at lines 469–514 of `martin/first-successor/2026-12-30/first-jump.tex` and its audit, at `original manuscript checkpoint` commit `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`. The private inputs are excluded from this archive. See `evidence/Pins.txt` for the exact source digests.

The public provider is `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`, directory `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`, using stock `8460a860bba650934c176d30c69b5152e1217967`. The environment uses Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The internal modules need only the monograph providers and Lean's bundled modules. Direct provider imports appear in `providers.txt`. The 400 provider sources and objects used by this package have individual hashes.

This package proves the scalar component separately from the earlier external tape package. It uses M's own numbers, tapes, fair measures, joins, Borel graphs, oracle computations and Martin-Löf tests. No standardness, AD, DC, invariance or monotonicity premise is required. It does not assert the coding schedule, minimum jump, finite trial argument or the final Martin II theorem.

## Integration

Open `IU16410 IU823FO IU821FO IU8111 IU8114`. The model is `Model.{u}`, numbers are `N M`, tapes are `Real M`, open codes are tapes and graph codes are objects `M.obj`. The definitions use the existing `RR.Internal.Cubical.rank` and `RR.Internal.Rounding.times`. The scoped symbols ⊞, ⊠ and ∸ denote internal addition, multiplication and truncated subtraction. Full checked signatures and axiom lists are in `evidence/Client.txt`.

| Need | Declarations |
| --- | --- |
| Literal polynomial, slopes and grid refinement | `Receipt.literal`, `two_sided`, `homogeneous`, `cell_mono` |
| Two expansions, existence and strict order | `Graph`, `coded_graph`, `onto`, `total_image`, `separation_forward`, `separation_reverse` |
| Fixed choice on the joined tape | `transform_graph`, `transform_borel`, `transformD` |
| Independent coefficient counts | `recover_pair`, `unpair`, `pairRanks_card`, `independent_counts` |
| Marginal and joint laws | `marginal`, `joint`, `OneLaw.exact`, `TwoLaw.exact` |
| Exact finite inequalities | `marginal_count`, `joint_count`, `OneLaw.charge_bound`, `TwoLaw.charge_bound`, `TwoLaw.charge_reverse` |
| Determinant enclosure | `determinant_identity`, `det_grow`, `outer_det_grow`, `det_precision`, `TwoLaw.abs_density` |
| Exceptional sets | `atom_thin`, `dyadic_null`, `OneLaw.ae`, `TwoLaw.ae` |
| Effective compact projection and cost | `cellPC`, `compact_projection`, `emitPC`, `emit_charge`, `effective_pullback` |
| Randomness and the least tape | `random_preimage`, `random_nondyadic`, `least_pullback`, `joined_minimum`, `minimum_pullback` |

For denominator D = 2ⁿ, the scalar polynomial at ranks s,t,b has numerator 8bD³ + b(D−b)(sD+bt) over 8D⁴. The graph is the intersection of the closed cell tests at all internal n. Chord slopes lie between 3/4 and 5/4 in the integer form proved by `two_sided`. `Separated X Z` means that at some depth X's closed rank interval is strictly below Z's. This excludes the two adjacent names of a dyadic point. `transform r X` picks the lexicographically first compatible output. Its Borel code takes `join r X` with r itself the interleaved coefficient pair. `transformD` supplies the monograph's `BiD` interface.

The probability statements are native open-law statements. `BoundBy U j p q` means q times the charge at every horizon is at most p times the full level size. The bridge to `RR.Internal.OpenMass.AtMost` is `boundBy_iff`. For any target family U, the law returns B whose levels require every compatible output expansion to be in the target. It also supplies covers of arbitrarily small cost outside which these levels agree simultaneously with the fixed Borel choice. The joint open code uses the interleaving of the two outputs, both evaluated at the same r. The marginal strip factor is exactly 8ℓ²/(ℓ−1), including at the two endpoints.

For the joint law, at a separating depth n with ranks b < c, the point-grid determinant numerator is D(c−b)b(D−b)c(D−c), with denominator (8D³)². The finite proof counts independent slots modulo D, c−b and the two weights. The lower endpoint product uses the five lower bounds b, D−b−1, c, D−c−1 and c−b−1. `absDet` takes the ordered product times D, in either orientation. Each positive lower product gives the inverse-determinant upper bound on *all* horizons. Such a depth exists. At every finer mesh, the point-grid determinant is sandwiched by the scaled endpoint products. Their difference is at most 6D⁵ over (8D³)². These formulas specify the inverse-determinant cut without any real-valued external integration over M.

At fixed r, `minimum_pullback` takes `TLe r O`, `Computes (bit O) α` and `Enumerates α U`. It returns one O-computable enumerator for the complements of the pullback levels. For each native random least output the unique source is random, non-dyadic, least in the pulled-back level and belongs to an internal strip. The proof of random preimage uses the public `IU8114.Oracle.universal_test`. The projection has exact charge bound 5/4 by four-to-five finite packing. The code uses one test-index shift. Minima use the first differing bit via `Earlier`. The internal conclusions establish non-dyadicity, the property used for uniqueness, with no separate irrationality classification.

## Reproduction

Use a private checkout of the public provider at the pinned revision with its dependency layout. From the extracted directory run

```bash
sha256sum --quiet -c SHA256SUMS
./replay.sh /absolute/path/to/a43-relative-randomness
```

The script checks the pins and source hashes and reuses matching compiled public dependencies. Missing dependencies build via the preserved stock recipes and `providers.py`. For a clean rebuild of public dependencies use a fresh private checkout. The proof modules and receiving client build into `verification/` with warnings treated as errors. Their object hashes and the client transcript must match the receipts.

The named check runs Lean's `leanchecker` on the 18 modules. The separate verifier adapts the pinned `KernelAtlas.lean` by changing only the local prefix, receiving import and roots. It reads every local theorem's transitive dependencies and the 48 targets, rejects unsafe or partial dependencies and extra axioms, then replays 2,116 declarations from an empty kernel environment. It compares the reconstructed types and checks the named targets. Both procedures use Lean's kernel. The verifier is outside the proof imports. The evidence directory includes both transcripts, declaration dependencies, hashes and checked signatures.
