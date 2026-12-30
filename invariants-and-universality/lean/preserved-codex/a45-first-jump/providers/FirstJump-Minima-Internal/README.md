# FirstJump.Minima.Internal

Private Lean source and receiving checks for the random-minimum and forward-implication argument in the first-jump manuscript. The entry point is `import FirstJump.Minima.Internal`. Definitions and proofs are in the namespace of that name. The external tape proof at local checkpoint `88c24546a873e7a54316de3734b291bbf65ef8d2` is independent of this package. The internal modules import no external tape proof.

## Scope

The argument works for an arbitrary `M : IU823FO.Model.{u}`. All positions, program inputs, clipping bounds, cardinalities, convergence stages and test levels belong to `N M`. All tapes are `Real M`. The monograph's `Computes` includes internal representation of the function. The receiver uses the existing `AD M`, `DC M`, `RR.Internal.DegreeMap F`, and `RR.Internal.OnCone` interface. The forward chain itself needs only the identity lower bound in the last implication. It uses no uniform invariance or order preservation.

The result is the internal component for lines 146–183, including (i) → (ii) → (iii) → (iv). No claim about (iv) → (i), the other packages or a monograph edition is made here.

## What to import

See `evidence/API.txt` for the definitions and elaborated theorem types. `MinimaInternalCheck.lean` imports only the entry point and checks the producer, both orders of van Lambalgen and the entire chain against independently expanded definitions.

- `exists_randomMinimum` constructs the lexicographically least survivor of the first open level. It retains the zero preference from the internal compactness proof and proves it at all internal positions. The first paper level is index zero in the code. Its section budget is one half.
- `effectivelyClosed_iff` identifies decidable prefix presentations with complements of arbitrarily enumerated oracle opens. A trial can have an unbounded numerical word name even if the emitted prefix is short. The proof pads both word length and trial time. `UniformOpen` uses one internal function for every level. `universal` uses the monograph's `RR.Internal.Joint.test` and `JointOpen`.
- `GridAt.restrict` identifies the internal number of interleaved prefixes over a horizontal clopen with the count of pairs over its list. `GridAt.markov` bounds the heavy sections. `pair_of_random` uses the internal geometric sum to obtain one horizontal level that controls an entire vertical test. `vanLambalgen`, `vanLambalgen_rev` and `ae_random` use the actual interleaved join. The last result gives a single internal fair-null exceptional set.
- `RandomMinimum.approx` computes successive clopen minima. `Approx.stable` and `Approx.persistence` give eventual agreement and permanence of a matched prefix. `RR.Internal.Cubical.rank m i` is the numerator of the binary scalar prefix at denominator `pow i`. All rational comparisons are by internal cross multiplication. `RandomMinimum.leftCE` produces the dyadic approximation. `LeftCE.name` supplies a normalized computable rational sequence starting at zero. `RationalLeftCE` in (iv) accepts arbitrary computable natural numerators and positive denominators with the correct strict dyadic lower cut.
- `Approx.jumpCheck` decides the strict lower cuts of all prefix ranks in the jump. Searching for the least missing integer computes the path. Conversely `Approx.findStage` uses the join of the oracle and path to locate an agreeing prefix. The first-halting prediction theorem in `RR.ModelPredict` rules out a later halt at a missed test level. `RandomMinimum.le_jump`, `RandomMinimum.jump_le`, and `RandomMinimum.jump` expose both reductions and degree equality.
- `NonBase.same_enumeration` gives a single internal code computable in both stronger oracles. `TwoTests` requires only the null difference and the specified second budget. `twoTests_iff_fairNull` proves the equivalence with a separate actual set of exceptions formed by separation for each level. The existential output representatives in `At` may differ. The proof reconciles them by `degree_eq`.
- `i_to_ii`, `ii_to_iii`, `iii_to_iv`, `forward`, and `ad_forward` are the receiving chain. For instance, `ad_forward M ad dc F map lower` has type `Forward F`. No selection of representatives as a function is used.

## Pins

The checked written sources are in original manuscript checkpoint at `0ab11dc04a6ae2c4e722aa258edc30776b540ee8` under `martin/first-successor/2026-12-30`. The SHA-256 digests of `first-jump.tex` and `first-jump-audit.md` are respectively `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e` and `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`.

Public A.4.3 sources come from shalunov/math at `770747973d3b438194ff8a0ca5c55c2ee43d281f` under `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`. Its stock manifest pins `8460a860bba650934c176d30c69b5152e1217967`. The six direct public imports are `RR.ModelStatement`, `J821Thin`, `YuDCNative`, `RR.ModelJointLaw`, `RR.ModelCover`, and `RR.ModelCubeRank`. `ProviderObjects.sha256` checks 263 local and 93 stock modules against the published hashes.

Lean 4.35.0 uses commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The companion Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`. This internal branch restricts the Lean import path to the local and provider object directories. It does not import Mathlib.

## Replay

Use the public A.4.3 environment with its documented dependencies and compiled providers. For a clean provider tree, follow that tree's bootstrap and run its `./replay.sh providers` and `./replay.sh build`. From this private source directory run

```sh
sha256sum --quiet -c SHA256SUMS
./replay.sh /absolute/path/to/a43-relative-randomness
sha256sum --quiet -c evidence/Objects.sha256
sha256sum --quiet -c SHA256SUMS
```

The script checks the pinned providers, builds the proof modules and client with warnings as errors, and records the receiving signatures. It runs the stock named replay on every proof module and the receiving client. A separate verifier adapted from the public `KernelAtlas.lean` then collects all local theorems and the named roots, follows types and bodies, rejects partial and unsafe dependencies, audits all axioms, and replays the closure in an empty kernel environment with type comparisons. The verifier is never imported by the proofs. These are independent processes using the same Lean kernel.

## Independent checks

All 14 local modules, including the receiving client and import hub, passed stock named replay. The separate empty-kernel verification checked all 33 named targets. Its transitive closure has 1,561 declarations, including 136 local theorems and 52 other local declarations. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The optional mixed client imports both the checked external package and this internal package. It is excluded from the internal replay and has a separate receipt in `evidence/Interop.txt`. To reproduce it after both packages have compiled, run

```sh
./interop.sh /absolute/path/to/a43-relative-randomness /absolute/path/to/FirstJump-Minima
```

This command checks the external source manifest and both object manifests, creates a joint import directory under the local build directory, and prints the two sets of elaborated types side by side. It never writes into the external package.


For the additional stock replay of all imported declarations, including those unused by these proofs, pass `--stock-fresh` as the second argument to `replay.sh`. This slower check writes `build/StockFresh.txt`. Its output is separate from the checked dependency closure in `evidence/Kernel.txt`.
