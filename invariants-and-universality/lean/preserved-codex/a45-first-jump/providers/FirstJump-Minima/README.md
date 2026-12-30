# FirstJump.Minima

Private source package for the ordinary tape interpretation of the random minima argument. Import `FirstJump.Minima`. All proof declarations are under `FirstJump.Minima`. The receiving client imports only the hub.

## Scope and pins

- Written proof and audit at original manuscript checkpoint commit `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`, directory `martin/first-successor/2026-12-30`. This package addresses the theorem statement and lines 146–183 of `first-jump.tex`. Its SHA-256 is `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e`. The SHA-256 of `first-jump-audit.md` is `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`.
- Public providers at shalunov/math commit `770747973d3b438194ff8a0ca5c55c2ee43d281f`, directory `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`. The original stock source manifest pins `8460a860bba650934c176d30c69b5152e1217967`. The package uses only the import closure of `RR.Pullback`, `RR.Binary`, `RR.Jump` and `Mathlib.MeasureTheory.Integral.Lebesgue.Markov`.
- Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- The external statements use the genuine Chapter 8 names `Tape`, `tapeOracle`, `ActualTuringLe`, `actualDegree`, `jumpTape`, `MissingMass.join (y,m)`, `fairHaar`, `MartinLofRelative`, and `oracleEnumeratedLevel`. The parameter `F : Tape → Tape` is arbitrary. These forward implications use no invariance, measurability, or determinacy hypothesis. Only the last implication requires domination of the identity on a cone. They specialize to ordinary invariant Borel lifts. The degree statements use `H : ActualDegrees → ActualDegrees` and the exact monograph predicate `RR.At H P` for an output representative. These proofs do not choose a lift.
- No theorem about the reals and naturals of an arbitrary internal ZF model is asserted here. The separate `RR.Internal` interpretation needs its own proofs. The reverse implication (iv) to (i) also lies outside this package.

## Interface by module

| Module | Declarations and mathematical content |
| --- | --- |
| Basic | `UniformOpen` gives one partial oracle-recursive function enumerating the whole family. `EffectivelyClosed` means its complement is a level at zero. `LexLE` compares the first differing bit. `RandomMinimum y m` requires `m` to be random over `y` and the lexicographically least element of an effectively closed class containing it. `enumerate_event` compiles a positive enumeration operator on a c.e. parameter and a tape to actual cylinder codes. |
| UniversalJoint | `universal_joint` supplies an oracle-free enumerator of the joined test. `universal_joint_open` and `universal_program` give the product topology and the book's `IsUniversalTest` formulation. All levels are `RR.Universal.level`. Index zero corresponds to level one of the paper. The mass budget is `fairTestBudget n = 2^-(n+1)`. |
| Compact | `least_of_closed`, `exists_randomMinimum`, `EffectivelyClosed.semi_disjoint`, and `EffectivelyClosed.jump_nonextendible`. A finite query is certified by one sufficiently late stage of the increasing cover. |
| LeftCE | `RandomMinimum.leftCE` gives computable dyadic numerators at denominators `2^s`. The resulting nondecreasing rational sequence starts at zero and converges to `(RR.Binary.number m).val`, the scalar given by `Real.ofDigits`. The construction reads successive clopen minima. `LeftCE.rationals` gives actual rational names with both numerators and positive denominators computable in the oracle. This specialized witness is sufficient for the forward implication. A transfer theorem that takes arbitrary rational names can instantiate them with these dyadics. |
| Jump | `RandomMinimum.jump`, `.le_jump`, `.jump_le`. For each length, membership in the strict lower cut of the minimum prefix integer is c.e. by compactness. The family of cuts computes the tape by a least missing integer search. Its join with the base therefore has a relative c.e. representative. `RR.relative_complete` supplies both reductions, using the published missed-level prediction argument on the actual diagonal programs. |
| Sections and Pair | `pass_rectangle` bounds the exceptional sections using `RR.Mass.threshold_test`, catches them in one horizontal test, and extracts a uniform vertical test at the missed level. `vanLambalgen`, `vanLambalgen_rev`, `swap_random`, and `ae_random` refer to the book's interleaved join. |
| Positive | `EffectivelyClosed.positive` gives positive measure in the presence of a relative random, and `EffectivelyClosed.singleton` computes a closed singleton. |
| Chain | `CommonRandom`, `NonBase`, `TwoTests`, `CommonTest`, `Cofinal`, and `i_to_ii`, `ii_to_iii`, `iii_to_iv`. `NonBase.same_enumeration` gives an enumeration function recursive in each of the two stronger oracles. The two program indices may differ. The direct quotient versions are `degree_i_to_ii`, `degree_ii_to_iii`, and `degree_iii_to_iv`. |

## Receiving the interface

The exact elaborated definitions and signatures are in `evidence/API.txt`. Use `MinimaCheck.lean` as an example consumer. Its theorem `forward` expands the quantifiers over real programs and fair measure. The theorem `forward_degrees` checks the same chain on the quotient with general computable numerator and denominator witnesses at (iv).

For transfer, `RandomMinimum.leftCE` and `LeftCE.rationals` give a normalized approximation to the same scalar. The hypothesis for an arbitrary source of the transfer lemma should allow arbitrary computable rational approximations. The dyadic witnesses produced here suffice for the forward implication. The property `TwoTests` has the full null-difference statement and does not require membership in the second sequence. For selection, `ae_random` is the almost-everywhere conclusion for a fixed random, and `EffectivelyClosed.positive` takes an arbitrary random member. The tapes are joined in the order `MissingMass.join (y,m)`.

## Reproduction

Use the pinned public A.4.3 tree with its existing `env.sh` and dependencies. If using a fresh checkout, first run its documented dependency bootstrap, then `./replay.sh providers` and `./replay.sh build` in that tree. With compiled providers present the replay checks the 113 required modules and 132 companion files against their published identities and leaves the provider tree untouched. The 245 entries in `ProviderObjects.sha256` come from the public tree’s `evidence/LocalObjects.sha256` (29), `pins/StockObjects.sha256` (84), and `pins/StockParts.sha256` (132).

From this package directory run

```sh
sha256sum --quiet -c SHA256SUMS
./replay.sh /absolute/path/to/a43-relative-randomness
sha256sum --quiet -c evidence/Objects.sha256
sha256sum --quiet -c SHA256SUMS
```

The script compiles with warnings as errors and checks `MinimaCheck.lean` in a separate process. It then runs named `leanchecker` replay. `MinimaReplay.lean` adapts the public A.4.3 `KernelAtlas.lean` tool to the local modules and receiving client. It collects every local theorem and every named root, follows references through types and bodies, checks the axiom set, rejects unsafe and partial dependencies, replays the closure in an empty Lean kernel environment, and compares all replayed types. This is an independent receiving process using the Lean kernel. The replay code is never imported by the proof modules.


## Checked build

The clean source copy and working build produced byte-identical objects for the ten proof modules and the receiving client. The first level of evidence consists of the module hashes, printed interface, axiom lists, and named replay. The second records the kernel terms actually used. All 25 named theorem targets passed replay and type comparison. The closure contains 25,078 declarations, including 119 local theorems and 23 other local constants. The only axioms in that closure are `propext`, `Classical.choice`, and `Quot.sound`. The receipt covers the dependencies of the results, without a claim about unrelated Mathlib declarations or verification by another implementation of Lean.
