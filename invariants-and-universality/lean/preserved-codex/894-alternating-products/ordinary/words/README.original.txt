# Cohen words, ordinary interpretation

Private handoff for the finite ordered experiment in `words.tex`. Use `import CohenWords` for the whole package or `import CohenWords.Ordinary` for the three numbered results. All declarations are in the `CohenWords` namespace.

## Checked endpoints

- `theorem_3_1 A W` gives both conclusions for every earlier word, including the empty word. There is no alternation or fullness premise. All real and program choices are covered inside each ordered experiment. The test oracle is exactly A joined with V. The earlier tuple occurs in the forward oracle.
- `corollary_3_2 A W h` applies the explicit decoder `rule` on a full set, where `h : Alternates W`. The only arguments to the decoder are the cutoff and endpoint degrees. `single_rule a` quantifies the rule before all representatives and words.
- `lemma_3_3 A W` upgrades the mixed conclusion simultaneously to every final real avoiding all null effective Pi-three classes over the preceding oracle. `decode_weak_terminal A W h` also gives the entire parsing conclusion for every such last real on a full set for W, assuming that W followed by L alternates.

The public-facing word and tape lists in `Experiment` are chronological. Each C uses the residual filter and each L uses the almost-everywhere filter of fair Haar measure. The implementation `Full` stores lists in reverse so that recursion acts on the last letter. `finalTape` uses a left fold of the monograph join. `prefixes` is a scan from A, including the cutoff and endpoint degrees. The rule returns the empty word and singleton endpoint list off the domain of successful finite parsing. `path_unique` proves uniqueness using the minimum-base and greatest-earlier-degree clauses.

## Proof and scope

`accepts_semi` and `accepts_hits` implement the open search using finite deadlines. `witness_levels` commits the test before choosing an avoidance level. `cat_suffix` and `mix_suffix` estimate the actual finite lotteries, using fixed-cardinality rows and independent selection of output bins respectively. `atom_computes` proves the majority argument for partial programs. `backward` and `wins` propagate the risk through the exact ordered quantifiers. `localized` supplies the Borel localization used by `cat_fixed` and `mix_fixed`. Countable intersections give `category` and `mixed`, which discharge all local clauses of the parser. `failure_eq`, `piece_pi` and `fixed_weak` implement the effective complexity argument, including invalid-test overspending and partial computations.

These proofs are for ordinary ambient tapes and degrees. They do not assert an arbitrary-model ZF+AD+DC interpretation. No §8.9 transfer objects were available. No prior dependencies were rebuilt.

### Pointwise assertion for every prescribed 1-generic

This extra assertion at empty P and target G is separate from the full-set result `lemma_3_3`. The checked adapters `generic_weak` and `weak_pair` take exactly the fixed-G almost-everywhere implication. The dependency `Predecessor.Ordinary` exports `LeastPred.recover` with that literal type. In a workspace with both imports, for `g : FirstJump.Prescribed.OneGeneric A G` and `w : CohenWords.WeakThree (join (A,G)) T`, use

```lean
CohenWords.generic_weak (LeastPred.recover A G g) w
CohenWords.weak_pair g (LeastPred.recover A G g) w
```

These two cross-package applications have not been compiled here. The lead's 14 ordinary precursor objects matched their digests. The import probe stopped at the missing `FirstJump.Shifted.Density.olean` with expected SHA256 `38ad9abcb3b3a1ae0993b051c5253d6bff7b64bbb0764a7ac2cbdf69d7098cac`. See `words/evidence/Predecessor.txt` for the exact lead receipt, object hashes and probe diagnostic. The main endpoints above have no dependency on this packet.

## Reproduction and evidence

The source note is `words.tex` in Library `[private Library identifier omitted]` with archive SHA256 `0de4aec62d6843dee4352e7cf71a3b665c27c6e4bbacc04cb34e48b90f24c456`. The note and provider pins are recorded in `words/evidence/Pins.txt`. The initial inventory in that file predates checking the lead's separate private archive.

Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The sole external import is `FirstJump.Prescribed.Literal` from `FirstJump-Prescribed-private-785aa314.tar.gz`, SHA256 `88e0d138288aa6bfae66b7e7d1e9999e53ec2b7c0f271681f47c002e8ff886c2`. That packet uses the A.4.3 monograph modules at `770747973d3b438194ff8a0ca5c55c2ee43d281f`. The public source paths in `Providers.sha256` are relative to the monograph checkout. The public object paths in `PublicObjects.sha256` are relative to the A.4.3 directory. `Warm.sha256` identifies the pre-existing prescribed-tape objects.

With those existing imports on LEAN_PATH and the toolchain on PATH, run `words/check.sh`. It checks source digests, compiles only this package with warnings as errors into a separate directory, compares the imported client transcript, and replays the new modules with leanchecker. The retained receipts come from incremental checks. `Kernel*.txt` together cover all 47 proof modules. The umbrella has imports only. `Client.txt` records 442 named checks and axiom reports, using only subsets of propext, Classical.choice and Quot.sound. `Source.sha256` and `Objects.sha256` identify the exact source and locally compiled objects. This archive contains source and receipts.
