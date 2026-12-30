# FirstJump.Transfer

Private proof component for integration and review. The scope is Lemma 4 of the December 30 paper, lines 184–242, together with the cited test and scalar definitions. The audit was checked for the endpoint and oracle conditions. The proof imports the checked Minima provider for the preceding lemma and its oracle definitions. It also proves transfer between arbitrary left-c.e. random tapes.

## Applying the result

Import `FirstJump.Transfer`. All new proof declarations are under that namespace. Here is the principal signature with the book's namespaces open.

```lean
theorem transfer {y f z : Tape} (hf : ActualTuringLe y f)
    (ht : Minima.CommonTest y f) (hz : Minima.RandomMinimum y z) :
    ∃ V W : ℕ → Set Tape, Minima.UniformOpen f V ∧ Minima.UniformOpen (jumpTape y) W ∧
      ∀ n, z ∈ V n ∧ V n ⊆ W n ∧ fairHaar (W n) ≤ fairTestBudget n
```

In the application take `f` to be a representative of the output degree at `y` and `z` the chosen minimum. The initial target `r` is existentially quantified in `ht`. The proof obtains the new target’s approximation from `Minima.RandomMinimum.leftCE`. The theorem has no argument concerning the minimum's jump degree or any rule converting one test enumerator to another. This local argument needs no determinacy, invariance or lift hypothesis.

* `scalar z` abbreviates `(RR.Binary.number z).val`. The theorem `scalar_sum` equates it to the binary series.
* `LeftCE y z` requires a nondecreasing sequence converging to that scalar. Each term is a quotient of natural numbers with a positive denominator, given by two actual total functions recursive in `tapeOracle y`. The lemma `leftCE_iff_signed` allows signed numerator names. The lemmas `leftCE_of_codes` and `leftCE_of_prefixes` handle paired rational codes and finite binary prefixes.
* Each `Levels` witness is one `Nat.RecursiveIn` partial function for all levels. The two oracles are `tapeOracle f` and `tapeOracle (jumpTape y)`. The first program must catch `r`. Only the measure of its difference with the second is assumed zero. The output first program catches `z` and its entire level is a subset of the corresponding second level.
* `transfer_programs` exposes the two input and two output partial functions directly. See `Replay.lean` for a checked consumer using raw functions and limits. The printed types and axiom checks are in `receipts/Client.txt`.

The lemma `transfer_rational` accepts the paper’s arbitrary rational name of the source and the exact `Minima.TwoTests` and `Minima.RandomMinimum` predicates. The more general `transfer_leftCE` accepts an arbitrary random left-c.e. destination. Under `ActualTuringLe y f`, the lemma `commonTest_iff` equates `Minima.CommonTest` with the existential condition formulated using arbitrary increasing rational names. The reverse direction uses `Minima.exists_randomMinimum` and retargets the tests there. It requires no recoding lemma about minima.

## Proof guide

| Paper step | Checked declarations |
| --- | --- |
| Scalar law and exceptional points | `binary`, `PrefixData.law`, `irrational`, `off_grid` |
| Effective rational names starting at zero | `normalize`, `RC.nodes`, `bad_effective`, `Intervals.pull` |
| Comparison test, missed level and slope | `bad_cost`, `missed`, `comparison`, `Grid` |
| Half-open interpolation and partial rational evaluation | `interp_eq`, `interp_mono`, `interp_lipschitz`, `interp_limit`, `interp_program` |
| Uniform dyadic interior enumeration and mass | `dyadic_effective`, `PrefixData.dyadic_mem`, `PrefixData.dyadic_mass`, `PrefixData.dyadic_inter`, `PrefixData.dyadic_mono` |
| Strict comparisons and transport | `strict_semi`, `move_dyadic`, `move_effective`, `move_hit`, `move_mono`, `Intervals.trim` |
| Greedy covering, shifted budgets and output | `greedy_finite`, `greedy`, `move_cost`, `shift_cost`, `transfer`, `transfer_programs` |

The program uses finite cylinder counts to witness strict mass comparisons. The identity `move_dyadic` shows that this computes precisely the union obtained from the dyadic interior. The final enumerations intersect that union with the open unit interval before pullback.

For a retained longest interval of length d starting at q, every discarded neighbor has its image in the interval from h(q) − cd to h(q) + 2cd. Monotonicity and the slope bound at contributing left endpoints suffice. This combines the greedy disjoint selection and the component estimate in a single induction. The removed part of the source set pays at most 6c times its measure. Countable exhaustion gives the same estimate for the whole family. The proof never evaluates h at a right endpoint beyond its domain.

Level n in the monograph has budget 2^(-(n+1)). Paper level 1 is Lean level 0. Comparison uses k ≥ 1 and the output at Lean level n uses both inputs at n+k+3.

## Source identities

* Private reference in `original manuscript checkpoint` at `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`, directory `martin/first-successor/2026-12-30`.
* `first-jump.tex` has Git blob `0a43cc1cb8729a54ce6a7c5ed9070943f2b7d4d8` and SHA-256 `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e`.
* `first-jump-audit.md` has Git blob `8a2633e28726ddeb95d3c7e2da7eea940192f68e` and SHA-256 `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`.
* Public A.4.3 in `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`, directory `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`. The stock pin in its `prepare.py` is `8460a860bba650934c176d30c69b5152e1217967`.
* The direct public monograph imports are `RR.Binary`, `RR.Prediction`, `IUYuRecordCheck` and `JPCube`. The checked provider closure contains 107 objects, each matching its published SHA-256. See `receipts/Providers.sha256`.
* Use Lean 4.35.0 on Linux x86-64 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

* Private Minima source at `88c24546a873e7a54316de3734b291bbf65ef8d2`, archive SHA-256 `e97eb45199765109a780b47f1150e80d7f784eb3031a197e83abe77e9ed482f1`, manifest SHA-256 `2bbda0dfba6c7da96d33cc940c5e04fd14e35430429e703397568600d234f892`. Its ten proof objects are checked against the provider receipt. Its source stays in the separate authorized archive.

## Reproduction

Use the published A.4.3 build at the above pin. Its README describes the stock and dependency setup. The providers and build stages suffice. Make sure the Mathlib cache includes `Mathlib.NumberTheory.Real.Irrational`. Set A43 to the absolute path of the built directory containing its env.sh and build subdirectory. Set MINIMA to the extracted Minima source root containing its SHA256SUMS. The scripts build the ten provider modules into the same output tree as the Transfer modules, leaving the Minima source and receipts unchanged.

```sh
sha256sum --quiet -c SHA256SUMS
export A43=/absolute/path/to/a43-relative-randomness
export MINIMA=/absolute/path/to/FirstJump-Minima
./replay.sh
./independent.sh
```

Alternatively put the pinned Lean tools on PATH and the same public build and Mathlib objects on LEAN_PATH. With A43 set, the script also verifies the published provider hashes before running. No network access is needed once those dependencies are present. Rechecks write to `recheck/`. The shipped receipts contain no compiled objects.

1. `replay.sh` compiles all 11 local modules and the independent statement client with warnings as errors. It invokes the bundled leanchecker by module name, then runs `TransferKernel.lean`. This audit driver is adapted from the public A.4.3 kernel atlas and is outside the proof imports. It collects the transitive type and value dependencies of every local theorem and the named roots. It rejects unsafe or partial dependencies and any axioms beyond propext, Classical.choice and Quot.sound. It replays the closure in an empty Lean kernel environment and compares each resulting type. The outputs include `Named.txt`, `Kernel.txt`, `Objects.sha256` and the local dependency table `terms.tsv`.
2. `independent.sh` uses the bundled leanexport and the separate Nanoda kernel on the exported roots, with a hard error on any other axiom. It checks the export hash against `receipts/Export.sha256`. The large NDJSON file is regenerated locally. The configuration and export roots are in the script. The separate reader `CheckExport.py` checks that every selected root has type and proof references in the export and records the axiom names in `Export.txt`.

This archive is for private review of this component. It makes no claim about compilation of a larger first-jump theorem or its internal model interpretation.
