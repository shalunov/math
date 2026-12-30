# FirstJump.Scalar

Private review package for the two independent coefficients in the first-jump proof. Import `FirstJump.Scalar`. The independent client is `FirstJump.Scalar.Receipt`. The entry module never imports the client or the replay tool.

## Scope

This package proves the scalar argument for actual Cantor tapes in Mathlib, including the oracle-relative statement at a prescribed coefficient tape. It does not assert the subsequent coding estimates or the Martin II conclusion. The proofs use the ordinary external tape and randomness types. A separate internal-model argument is needed if the consumer works in the monograph’s `RR.Internal` setting with internal naturals and reals. There are no invariance, determinacy, degree-map, or analytical provider hypotheses in these results.

## Pins

* The private input was `original manuscript checkpoint` at `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`, directory `martin/first-successor/2026-12-30`. The `first-jump.tex` blob is `0a43cc1cb8729a54ce6a7c5ed9070943f2b7d4d8` with SHA-256 `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e`. The `first-jump-audit.md` blob is `8a2633e28726ddeb95d3c7e2da7eea940192f68e` with SHA-256 `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`. Neither input is redistributed in the archive.
* Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, x86-64 Linux. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, with its own pinned dependencies.
* The public provider is `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`, directory `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`. It materializes stock sources from `8460a860bba650934c176d30c69b5152e1217967`. The explicit non-Mathlib imports are `RR.Binary`, `RR.Universal` and `PrintedRawMissingFairSplit841`. Their full import closure built from the preserved sources. The 108 public objects and 132 additional parts are listed in `evidence/PublicObjects.sha256`.

## Integration

All new results are under `FirstJump.Scalar`. The type `Tape` is `InvariantsUniversality.Chapter8.RawBudgetGame.Tape`. `val w` is definitionally `(RR.Binary.number w).val`. The streams in `coeff` are selected using `InvariantsUniversality.Chapter8.MissingMass.split`. They are independent for `InvariantsUniversality.JPCube.fairHaar`. The two coordinates have Lebesgue law on the closed unit interval by `coeff_law`.

| Consumer | Declarations |
| --- | --- |
| Literal formula, interval bounds and bijection | `ψ_formula`, `ψ_deriv_bounds`, `ψ_strictMonoOn`, `ψ_bijOn`, `ψ_lipschitz` |
| Fair tapes and expansion | `val_preserving`, `expand_preserving`, `T_rel`, `measurable_T` |
| Uniform bound on strip and exact joint determinant | `marginal`, `joint`, `det_rows`, `pair_preimage` |
| Null exceptions and continuity at the transformed scalar | `ae_irrational_T`, `ae_joint_unique`, `ae_continuousAt_T` |
| Graph, interval and pullback | `closed_Rel`, `graph_iff`, `graph_effectively_closed`, `strip_effectively_closed`, `closed_pullback_family`, `pullback_enumerates` |
| Fixed-coefficient transfer of tests | `allIn_enumerates`, `allIn_mass`, `allIn_test_mass`, `random_preimage_unique` |
| Minima | `earlier_images`, `random_minimum`, `compact_random_minimum` |

The relation `Rel r w m` means `val m = ψ r (val w)`. For measure calculations `T r w` uses the floor-based binary expansion, with constant true at one. The relation retains both expansions at a tie. The single-tape effective graph uses `join (r, join (w, m))`. The complement of `strip (k+3)` has a uniform enumeration. The order on tapes is the ordinary lexicographic order `toLex w ≤ toLex z`. The predicate `Least K m` combines membership with the comparison against each member of K.

`Enumerates x U` is an existential over one `Nat.RecursiveIn (tapeOracle x)` program whose `oracleEnumeratedLevel` agrees with every level of U. The compact-projection algorithm checks all length-N prefixes for a strict finite grid exclusion or a finite witness of membership. The rational-null test covers both possible expansions. The random-preimage argument uses the existing universal test, its mass bound, and its avoidance theorem. The transfer of measure uses a canonical input expansion for each real scalar, and holds for every set U even when only one dyadic name belongs to U.

The client restates the polynomial with explicit even and odd bits, constants, measures, graph and random minimum. Full signatures and axiom lists for 38 named results are in `evidence/Client.txt`.

## Reproduction

Use a private checkout of the public provider directory at the exact pin above. Follow its dependency setup for `../deps/lean` and `../deps/mathlib`. A matching compiled provider closure is reused after hash checks. When the objects are absent, the script builds only the needed closure using the provider's stock recipes and the local `providers.py` recipes. Run from the extracted package.

```bash
sha256sum --quiet -c SHA256SUMS
./replay.sh /absolute/path/to/a43-relative-randomness
```

The script checks every project source with warnings as errors, compares all 13 compiled objects with the receipts, and runs the bundled `leanchecker` on the named modules. Next `verifier.py` adapts the pinned public `KernelAtlas.lean` verifier by selecting this package, this receiving client, and `targets.txt`. It walks the types and bodies of every local theorem, rejects unsafe and partial dependencies or additional axioms, and replays that closure from an empty kernel environment. It compares every reconstructed type and checks each target is a theorem. The verifier is separate from the proof. Both checks use Lean's kernel. They exercise independent receiving environments, without claiming a second kernel implementation or replay of unrelated Mathlib declarations.

The exact receipts, including the dependency table, are in `evidence/`. Reproduced logs and objects go in `verification/`. The archive contains no borrowed source checkout, binary dependencies or compiled objects.
