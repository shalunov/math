# Content of a degree · §8.11.2

The proof is in [IU8112ContentOfDegree.lean](src/IU8112ContentOfDegree.lean). The endpoint is `Content8112.printed_content_of_degree_8_11_2` at line 2980. The only hypothesis is that the physical tape b computes the diagonal halting jump of the constant zero tape.

For the Turing degree of x, the infimum of admissible fair masses is one exactly when the degree contains a Schnorr random relative to b. Otherwise the infimum is zero. In the first case the degree contains an ordinary Martin–Löf random, and every such member is Schnorr random relative to b.

## Formalization

The public ingress provides oracle programs, partial evaluation, physical reducibility, open levels, fair measure, and relative Martin–Löf randomness. The new module uses the same tapes and enumeration. Test index n denotes printed level n+1. A numerical mass name outputs a natural a at precision k. Its interval is [a/2^(k+1), (a+2)/2^(k+1)], of width 2^(-k). A single total relative program on paired level and precision inputs supplies all names in a Schnorr test.

| Source line | Proof |
|---|---|
| 1071 | Strict comparison with finite stages gives uniform jump-computable mass names. |
| 1304 | The universal relative test uses shifted caps and catches exactly the nonrandom tapes. |
| 1368 | Its levels give arbitrarily small admissible covers of sets missing an eligible randomness class. |
| 1719 | A disjoint first-entry prefix basis yields repeated trials of exact power mass. If all tails remain in a small admissible open set, the tape fails a Schnorr test. |
| 2056 | Finite simulations and capped preimages prove Miller–Yu for the actual evaluator. |
| 2324 | A failed Schnorr test supplies arbitrarily late hits by uniformly small finite clopen pieces. |
| 2512 | Translation of the public program indices includes invalid encodings. |
| 2839 | A shrinking interval of allowed slot indices preserves negative halting decisions and leaves space for the next piece. The resulting tape has jump computable in b. |
| 2895 | The tail unions of capped slots obey the relative test budget. |
| 2947 | Both directions of Yu’s characterization hold under the printed hypothesis. |
| 2980 | The original conjunction follows by applying both results inside a single degree. |

The references are the [printed lemma](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1746-L1791), [Yu, Corollary 4.2](https://www.researchgate.net/publication/220394020_Characterizing_strong_randomness_via_Martin-Lof_randomness), and [Miller and Yu, Theorem 4.3](https://people.math.wisc.edu/~jsmiller8/Papers/initial.pdf#page=9). The two cited implications have Lean proofs in this source.

## Verification

* `pins.json` records the Lean release and commit, Mathlib commit, printed source, public provider, and new hashes.
* `source-order.tsv` lists the 41 public modules in import order followed by the new proof. All 41 exact public provider blobs remain at their existing immutable repository paths. The manifest gives their nominal paths; no public source duplicates are included here. The run reused 23 verified public objects and compiled the other 18 in isolation. The only other direct import is Mathlib.Computability.Primrec.List.
* `objects.tsv` records hashes of the observed objects and companion files. The package is source-based and needs no private predecessor. Object hashes identify this run and may depend on source paths and build settings.
* `receipts/compile-public.log`, `receipts/kernel-public.log`, and `receipts/paranoid-public.log` record the strict compile and independent named replays of the new module against its imports. The public import resolutions and 18 incremental compiler logs are included.
* `receipts/Audit.lean` and `receipts/audit.log` give the explicit type, its fully qualified printout, a definitionally expanded ascription checked against the endpoint, the underlying definitions and key heads, and the axiom receipts for all 232 new theorem declarations. The endpoint uses only propext, Classical.choice, and Quot.sound.

Run `sha256sum -c SHA256SUMS` at the archive root to check the files. With the pinned stock toolchain and Mathlib environment, put the verified public objects on LEAN_PATH. Their corresponding plain sources are pinned in the listed published Git paths and the exact order is included. Run `bash check-new.sh` to compile and replay only the new module in a fresh output directory and run the audit. Historical paths in the logs identify the original checks and are unnecessary for replay.

Publication preserves the new one-file independent proof and its named replays. Machine-specific log paths are elided; [the original log SHA-256 values](receipts/original-log-hashes.tsv) preserve the bound identities. No new proof or verification run was made for publication. The scope is the printed effective result about a degree of reals and oracle tests, not an ambient AD assertion about arbitrary functions on degrees.
