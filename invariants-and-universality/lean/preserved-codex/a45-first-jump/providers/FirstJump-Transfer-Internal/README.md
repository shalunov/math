# FirstJump.Transfer.Internal

This private Lean package proves the internal transfer lemma from lines 184–242 of the December 30 paper. Use it with `FirstJump.Minima.Internal` from the separate private provider archive. There is no dependency on the ordinary-tape proof. No other first-jump step, public release or monograph revision is claimed here.

## Receiving interface

```lean
import FirstJump.Transfer.Internal
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal

universe u
variable {M : Model.{u}} {y v m : Real M}

example (d : TLe y v) (h : CommonTest y v) (p : RandomMinimum y m) :
    ∃ V W, UniformOpen v V ∧ UniformOpen (jump y) W ∧ Budget W ∧
      ∀ n, OpenAt V n m ∧ ∀ t, OpenAt V n t → OpenAt W n t :=
  FirstJump.Transfer.Internal.transfer d h p
```

Take `v` to be the chosen representative of the value degree. The input `CommonTest` contains a source real, its relative Martin-Löf randomness, an arbitrary relative rational left name and two relative open enumerations satisfying equation (1) in the manuscript. The conclusion gives actual model codes whose first enumeration captures the selected minimum at every level. At each index every point of the first open set belongs to the second, including all binary boundary cases.

* `transfer_rational` takes a target satisfying `MartinLof y m` and `RationalLeftCE y m`.
* `transfer_twoTests d h p` returns the provider's `TwoTests y v m`.
* `commonTest_iff d` identifies `CommonTest y v` with `∀ m, RandomMinimum y m → TwoTests y v m`.
* `Replay.lean` expands the two output programs and the bounds for a receiving check. See `receipts/Client.txt` for the elaborated signatures.

The proof works at arbitrary `M : IU823FO.Model.{u}`. The local argument uses neither determinacy nor a global hypothesis on the degree map. No common random, invariance rule or monotonicity of a degree map enters the argument. Numeric quantifiers, program indices, all finite families, all charges, and every choice of level or mesh are over the model's `N M`. The scoped additive instances in Arithmetic relate that order and addition to Lean's verified additive tactic. External natural scalar multiplication there is only repeated addition by a numeral.

## Proof guide

**Rational normalization.** `rational_name` uses `RationalName` unchanged. At precision n, `rounded` counts those positive grid endpoints strictly below the nth rational, capped by the unit interval. `rounded_low`, `rounded_rise`, and `rounded_near` give normalized binary approximations by exact model integer arithmetic. `strict_prefix` compiles a one-cylinder-per-level test to rule out any tail of zeros for a random. The target name comes from the provider's `RandomMinimum.rational`.

**Comparison.** `clock` implements the paper recurrence with numerator at denominator 2^(s+k). `clockPC` computes it in the given oracle. `bad_stream` and `bad_budget` compile and charge all comparison levels by telescoping the increments. `missed` and `comparison` obtain one positive k for which the clock always stays under the corresponding prefix of the source. `clock_b` supplies the lower convergence bound. `clock_slope` bounds all differences.

**Interpolation.** `line` and `point` code the affine segments with an arbitrary rational coefficient p/q. `interpolate_cross` compares any pair of rational segment points after clearing denominators. `interpolate_unique` handles repeated abscissae. `evaluate` gives a single actual `IU8114.Finite.Out` program for first crossing. It halts exactly below the source. `parameter`, `exact_input`, `answer_below`, and `tends` check the coefficient, rational value and endpoint. The interval of real inputs uses `Domain`, the strict gap witnessed by disjoint prefix intervals. The function is represented by rational Cauchy names. `trace_pc` computes each name from the joined oracle and the argument. `trace_lipschitz` bounds every pair of rational approximants after cross multiplication. `trace_cauchy` gives output error at most 2^k/2^m after m bits. `trace_below` and `trace_limit` check the upper bound and approach to the endpoint from below.

**Transport.** A discrete specialization of the manuscript suffices. The compiled open map uses only windows with the left end at a clock node. At node i its image starts at the exact node ordinate. This avoids evaluating the general interpolator on every rational in the open-map program. A width of d input ticks at depth i+k maps to d output ticks at depth i. Windows are clopen unions of prefix cylinders indexed by half-open mesh intervals. They use the binary rank convention directly. This removes the need for a scalar change of measure or a separate conversion to Euclidean dyadic interiors. The general interpolation results above are proved separately.

* `endpoint`, `full_above`, and `hit` show these windows suffice. The input window ends just above the source's prefix. Every member lies in the source open set, and its image contains the target.
* `Above` asks for a strict half-width comparison at some finite stage. `above_mono` absorbs an internally null exceptional set using the strict gap. `transport_pc` produces a single oracle enumerator for every level. `moved_mono` proves literal inclusion on the outputs.
* `maximum`, `remove`, and `greedy_mask` perform longest-interval selection by internal definable induction. Each selected interval pays for the images of all intersecting intervals using a band of at most three of its scaled widths. Surviving intervals are disjoint from the selected band in the input. The strict half-width charge gives the factor six.
* `limit_family` uses model compactness on a clopen output stage. `common_mesh` moves all contributing witnesses to one internal depth. `cost_at` and `mass6` bound the charge of every output stage by six times 2^k times a source charge at that depth. `shift_cost` and `transport_budget` use the same index n+k+3 on both sides. The book indexes levels from zero with budget exponent S n.
* `transfer_names` combines the two different original oracles and `transfer` specializes it to the real Minima interface.

## Pins and verification

* The private manuscript and audit were read at `original manuscript checkpoint` commit `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`, directory `martin/first-successor/2026-12-30`. SHA-256 for `first-jump.tex` is `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e`. SHA-256 for `first-jump-audit.md` is `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`.
* A.4.3 is pinned to `shalunov/math` commit `770747973d3b438194ff8a0ca5c55c2ee43d281f`, directory `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`. The stock source pin in its `prepare.py` is `8460a860bba650934c176d30c69b5152e1217967`. The 356 provider hashes cover 93 stock modules and 263 RR modules. The new direct public imports are `J821Approx`, `J821Budget`, `RR.ModelCover`, `RR.ModelStatement`, and `YuTail`. The Minima provider imports `RR.ModelCubeRank`.
* Lean 4.35.0 is at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with the public toolchain's Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. The internal imports use the prelude and provider build alone.
* The authorized private Minima archive is `FirstJump-Minima-Internal-private-4136158.tar.gz` from commit `4136158b4d9eab6b3b661684338de09d29042c52`. Archive SHA-256 is `41c8e9b753acb7c24ca70fd05cdf599d4809996d3c2d40eacda9103ee6e8996c`, manifest SHA-256 is `d9ea96475c350de792cdb45e0ea7e28a87256c4d10033e15f75d4f2ec7560dc9`. All 13 import objects match the provider receipts. The Minima source stays in its separate private archive.

Use the public build instructions at the pinned A.4.3 checkout. Set the following paths to the resulting provider root and the separately extracted private Minima root. The private rebuild uses no network.

```sh
export A43=/absolute/path/to/a43-relative-randomness
export MINIMA=/absolute/path/to/FirstJump-Minima-Internal
sha256sum --quiet -c SHA256SUMS
(cd "$A43" && sha256sum --quiet -c /absolute/path/to/FirstJump-Transfer-Internal/receipts/ProviderSources.sha256)
./replay.sh --stock-fresh
./independent.sh
```

The rebuild writes under `recheck/`. `replay.sh` verifies the providers and rebuilds the Minima objects in a separate output directory. It compiles 27 proof modules and the client with warnings as errors. `leanchecker` replays all local modules from their imports. The optional `--stock-fresh` replays the complete client and all transitive imports from an empty environment.

The separate `InternalKernel.lean` driver adapts the public A.4.3 kernel atlas. It collects every local theorem plus 34 named roots, follows declaration types and bodies, rejects partial or unsafe dependencies, checks all axioms and replays the closure in a fresh kernel. It compares every resulting type. The closure has 3,507 declarations including 317 local. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. This offline driver is outside the proof imports.

`independent.sh` uses Lean's bundled exporter and the independent Nanoda kernel, with hard rejection of other axioms. `CheckExport.py` separately verifies the selected proof identities. The export file is regenerated locally. Its SHA-256 is in `receipts/Export.sha256`. The optional `mixed.sh` checks coexistence with the separately built ordinary package at private commit `77e9b35e2a3b4c52ff1cc17888e39e72d211e8d8`. Set `ORDINARY` to that package's verified output directory containing `oleans/`, `Minima.sha256`, and `Objects.sha256` before running `./mixed.sh`.
