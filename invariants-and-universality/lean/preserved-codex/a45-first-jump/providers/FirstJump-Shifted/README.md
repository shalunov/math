# FirstJump.Shifted

Private checkpoint of the shifted-description and cofinal-selection arguments in lines 243–370 and 435–468 of the 30 December first-jump proof. Import `FirstJump.Shifted.FromTransfer` for the result from condition (iv). Import `FirstJump.Shifted` for the lower-level post-transfer result. Exact types and axiom reports are in `receipts/iv/Signature.txt` and `receipts/Signatures.txt`. The lower-level entry points `FirstJump.Shifted.Selection` and `FirstJump.Shifted.Oracle` do not require the analytic providers.

## Interface

The principal results are `iv_ad`, `iv_degree_borel` and `iv_borel`. The degree versions take `RR.Cone (RR.At H ActualTuringLe)` and `Minima.Cofinal (RR.At H Criterion)`. The Borel version additionally takes a specified measurable lift. The ordinary tape version uses a measurable invariant function and the same cone and cofinal assertions on tapes. The actual criterion is

```lean
def Criterion (x r : Tape) :=
  ∃ m, MartinLofRelative x m ∧ Transfer.LeftCE x m ∧ Minima.TwoTests x r m
```

Here `Transfer.LeftCE` uses actual oracle-computable rational approximations, and `TwoTests` uses one program for each sequence of open sets and permits null differences. To obtain `criterion_iff`, the proof applies `Transfer.commonTest_iff` and `Transfer.transfer` to every designated minimum. It converts the resulting literal inclusion to the measure-zero difference. The reverse implication uses the minimum supplied by `Minima.exists_randomMinimum`. The cofinal argument intersects with the lower-bound cone and transports domination to the representative witnessing the criterion. The resulting selection has one program pair and cylinder for all selected inputs. It includes a continuous map into the simultaneous majorant family, the exact Coding bounds and a good schedule.

The post-transfer degree-map results are `shifted_ad` and `shifted_degree_borel`. Both accept `RR.Cone (RR.At H ActualTuringLe)` and `FirstJump.Minima.Cofinal (RR.At H TestAt)` for a map on `ActualDegrees`. The former uses the monograph's `InvariantsUniversality.Chapter8.OrdinaryAD.NaturalAD`. The latter uses a specified measurable `f` and `RR.Lift H f`. The ordinary tape version `shifted_borel` takes `Measurable f` and `RR.Invariant f` directly. No uniform transformation of indices or order preservation is required.

```lean
def TestAt (x r : Tape) :=
  ∀ m, Minima.RandomMinimum x m → Minima.TwoTests x r m
```

This is the assertion after transfer. It uses the original jump oracle and the original null-difference test predicate. The equivalence `at_join` makes the change to `x ⊕ m` by `Minima.RandomMinimum.jump`. The selection result for a general closed family is also available as `degree_selection_borel` or `degree_selection_ad`. The module `FromTransfer` supplies this assertion from the single left-c.e. target in (iv) by the separately verified Transfer proof. This package ends at selection and the Coding interface. It makes no claim about the reverse implication of the full first-jump theorem.

Here `NaturalAD` is the existing external ordinary-tape hypothesis. This branch uses Lean's ambient choice, including for representing an abstract degree map during the argument. There is no given measurable lift in its statement, and the output permits a separate representative at each selected point. This result by itself does not establish the interpretation in every internal model of ZF with AD and DC. That interpretation would use the separate `RR.Internal` types for model reals, naturals and maps. The Borel result has no AD hypothesis.

## What is proved

* `Game` proves countable cofinal selection, the determinacy games, continuity from finite causality and the reductions above a strategy code. `Oracle` supplies the two invariant cone dichotomies. The Borel case calls the monograph's Borel cone theorem.
* `Adjoin` applies `RR.Slice.fixed_parameter` to the cube with coordinates given by the base bits. An invariant Borel version for this slice comes from the monograph's orbit cover and almost-everywhere measurability. The proof applies the slice at both a fair tape and the join of two fair tapes. It joins with the auxiliary enumeration record directly. No totality of that record is needed.
* `Names` implements comparisons by natural numerators of either sign and positive denominators. `Names p c` allows both answers at ties. The Borel name uses strict comparison. `names_cuts`, `read_regular`, `regular_ae` and `joined_shift` give the oracle and almost-sure properties. `Decode` proves continuous decoding on valid names.
* `Projection` proves uniform effective compact projection by a bounded cover of the tape fiber. `effective_K` compiles its witness through `Minima.enumerate_event`. `Lex` proves the Borel graph and minimum facts, using `Minima.least_of_closed`. `FirstJump.Shifted.common_minimum` uses one witnessing name and `Minima.ae_random` for the same minimum over almost every shifted presentation.
* `Rows`, `Density` and `Condition` prove Borelness by countable sections, strict growth, Fubini in both regimes, and literal Condition P. Programs are actual Chapter 8 evaluator indices. `condition_ae` quantifies over every parameter, then almost every tape, then all representatives before choosing the indices and the cylinder. `high_iff` identifies the strict inequality with normalized conditional probability. `Family` gives a continuous selection, domination everywhere, degree equality on a cone, continuous decoding into the parameter set, a closed graph, Borel minima, and randomness relative to every input.
* `Simulation` enumerates finite evaluation records. Each trial checks the whole finite prefix below its record code, including padded comparison queries. It blocks on a tie and produces an idle proposal for an invalid live record. `run_open`, `run_ready` and `run_raw` prove openness, completeness on regular tapes and literal agreement with each oracle row. `Clipping` applies `Majorants.tape_majorants` to the simulation. `event_exact`, `good_event` and `good_containment` identify exactly the level for good tapes, retaining the null-difference bound. `B_eq` is the actual conditional section probability.
* `Parameters` is the supplied `Majorants.Family` for these events. In the entry point, `Analytic` includes lower semicontinuity, `Coding.Bounds`, a `Coding.Good` schedule and almost-everywhere domination. It uses `F.codingBounds`, `F.codingSchedule` and `F.codingDominates` from `FirstJump.Majorants.Coding`. No pointwise diagonal domination is asserted. A program index of level zero has mass budget one half. `indexAt j C n` translates each positive mathematical level `n` to row `(j,C,n-1)`.

## Pinned inputs

| Input | Identity |
| --- | --- |
| Lean 4.35.0 | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| shalunov/math, preserved A.4.3 | `770747973d3b438194ff8a0ca5c55c2ee43d281f` |
| A.4.3 stock manifest revision | `8460a860bba650934c176d30c69b5152e1217967` |
| original manuscript checkpoint, martin/first-successor/2026-12-30 | `0ab11dc04a6ae2c4e722aa258edc30776b540ee8` |
| first-jump.tex SHA-256 | `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e` |
| first-jump-audit.md SHA-256 | `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac` |
| FirstJump-Transfer-private-77e9b35.tar.gz | `9cd5b052e84ef5b41297faaff6e0a003f7674320342c154226408c6580e3dd5b` |
| FirstJump-Minima-private-88c2454.tar.gz | `e97eb45199765109a780b47f1150e80d7f784eb3031a197e83abe77e9ed482f1` |
| FirstJump-Majorants.tar.gz | `2a39b03e80383e8300c1bd186d99ecdfc0a96894c2e27e3c350477ff469f22e1` |
| FirstJump-Coding-private-ae041b1.tar.gz | `e3877cb1a4ec2202be0f927b763f0fd7a4c93c0198549a34923c6a1bfff7b6ef` |
| math-xmum/Brouwer, via Majorants | `0733484a2d5abc562d22dadd403e8a9006730448` |

The four private archives and the proof text are separate from this checkpoint. The 148 A.4.3 object hashes are in `receipts/Stock.sha256`. The orbit cover and orbit modules use the pinned stock sources from `stock.tsv`, which extend the providers used by A.4.3 itself.

## Import compatibility

The published `IUPrintedFiniteSupport871` provides its own `PFun` and `Nat.RecursiveIn`. The original upstream Brouwer umbrella import pulls in Mathlib's duplicates. Reusing the original full-Mathlib object files together produces an import collision. Use the combined build root for the integration. The supplied `narrow.py` stages the six pinned MIT modules from the verified Majorants archive under `build/narrow`. It replaces the three occurrences of a standalone umbrella import with selected Mathlib imports and leaves every proof body unchanged. The unmodified MIT license is retained and copied with the staged sources. All six modules and all ten Majorants modules, including the Coding adapter, are recompiled in this setting. Minima and Coding use the providers' original object hashes. The combined build has distinct hashes for the affected provider modules.

## Reproduce

Work in a private Linux directory. Put the four pinned private archives listed above in a sibling directory called `incoming`. Use a clean parent directory for preparation or reuse an existing matching A.4.3 tree and its dependencies. A cold preparation downloads only public dependencies. No publication step is included.

```bash
sha256sum --quiet -c SHA256SUMS
bash prepare.sh
bash build.sh
sha256sum --quiet -c receipts/Objects.sha256
bash verify.sh
bash verify-transfer.sh
cmp receipts/iv/Terms.sha256 build/iv/Terms.sha256
cmp receipts/iv/Roots.tsv build/iv/Roots.tsv
cmp receipts/Terms.sha256 build/replay/Terms.sha256
cmp receipts/Roots.tsv build/replay/Roots.tsv
```

For an existing combined build, `source env.sh` sets the Lean search path. Use the complete local `build/FirstJump` tree for downstream imports, including Transfer, Minima, Coding and Majorants, with the narrowed `build/Gametheory`. Lean resolves a package root from the first matching search path. A separate earlier `FirstJump` directory can hide sibling modules.

`prepare.sh` builds the public dependency closure and checks the unmodified analytic archive separately before the combined build. `providers.sh` performs the narrowed build. `minima.sh` checks 245 public files and all ten imported Minima objects. `build.sh` compiles all Shifted modules with warnings treated as errors. `transfer.sh` checks the public and Minima pins and all eleven Transfer objects. The disjoint receiving build is recorded in `receipts/Rebuild.txt`. The preparation commands were exercised in stages. The cold bootstrap script was assembled from these commands.

`verify.sh signatures` checks the client import and the named axioms. `verify.sh named` runs the Lean named module checker. `verify.sh independent` exports the 52 theorem roots, checks the names and exact axiom set, then feeds their entire transitive term closure to the Lean kernel, Nanoda and Lean4Lean. The export is generated on demand. Its digest, declaration identifiers and checker outputs are retained under `receipts`.

The recorded core run passed named replay of all 16 core modules. Lean and Nanoda accepted the term export. Lean4Lean checked 48,256 declarations. The two source builds produced byte-identical term exports. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

The seventeenth module `FirstJump.Shifted.FromTransfer` has its own receiving client, named replay, and Nanoda replay of the closure of six additional declarations. These include the three entry points starting directly from (iv). See `receipts/iv`. Rebuild this part using `bash verify-transfer.sh`. The provider sources are supplied through the four checksummed archives above. No public release or new edition is part of this checkpoint.
