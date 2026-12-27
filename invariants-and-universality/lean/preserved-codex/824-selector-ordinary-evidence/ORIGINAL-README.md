# §8.2.4 in bare ZF

This directory contains checked support for both clauses of Corollary 8.2.4. **The corollary remains open.** The original `Brief824.Corollary824` is a proposition definition. No proof of either whole clause, even in ZFC, is claimed.

## Inputs

The manuscript is `Source/InvariantChoice.tex`, lines 205–255, at Git commit `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`. Its Git blob is `2cc034353cd9a50c6549fd7924becdadce71f143`. The local printed source equals the bytes at that commit. The nominal public donor is `lean/preserved-codex/16410-scoped/CohenModel.lean` at `21b297b0a1a54ae3f0ae92c1385e09e73a115425`, blob `cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9`. It does not appear at the initial older public Lean commit. Neither input was changed.

The retained `{original-workspace-root}/scratch/brief/Candidate.lean` has 4,773 bytes and SHA-256 `e0a3403299d748c6a8c8ffebe15465c32ae0ec9d9f70c61638e70a7d25b2e9e4`. It uses `IU16410.Sets` and `IU16410.Formula`, including full first-order separation and replacement. Its ZF assumptions include no internal choice or distinguished-cardinal condition. The only direct import from the previous proof set is `Transfer824`. Its existing 22-module closure and original receipts were verified before and after this work. No prior proof was recompiled or kernel-replayed.

## New results

All names below are in the `Brief824` namespace. The new entry module is `Principal824`. The complete 57-file source delta is in `src/`.

* `Abacus.run_iff` and `Abacus.computes_iff` translate oracle register runs to and from finite lists of instructions and unary tally sheets. The model supplies the program, registers, time bounds, initial segment of each track and entire history. This uses the oracle abacus convention. No comparison with a separate single-tape Turing formalism is claimed.
* `UnionCode.plain_iff` treats arbitrary numbered well-founded expressions with single coordinate tests, countable unions and single complements. A single real encodes the structure and all designated roots. Subexpressions may be shared. `UnionCode.ranked` exhibits an internal ordinal ranking. No separate normalization to a particular library's tree syntax is claimed.
* `Word.every_prefix`, `Word.only_prefix`, `Word.basic_exact` and `Word.allBasic_iff` verify the finite-string basis in both directions. The unary code gives all basic preimages together. `Ordinary.statement_iff` translates the entire two-clause target between these conventions.
* `Approx.project_both` builds a numbered projecting graph from a Boolean system. An edge extends a finite assignment, checks earlier constraints and requires true children for earlier false NOR gates. The model constructs a solution from a branch and conversely. The projection test concerns existential nonemptiness. The projected label need not be the original real.
* `Run.cone_graph` compiles the signed section or diagonal test **with** an oracle computation of the cone base. For each program the same code represents nonemptiness in the inner and outer models, and emptiness supplies the same ranking graph in both. `Run.no_hit` ranges over all internal programs. It recovers an inner program from any outer program using the checked finite-graph theorem. This avoids needing any enumeration by external naturals.
* `Run.joint_projection` handles two simultaneous computations from a single oracle. `restrict_ideal` projects nonemptiness and directedness back into the inner model and verifies downward closure. `ideal_transfer` also transports both signs of a fixed-base section inclusion and the diagonal cone conclusion. These transfer results require the actual inclusion `Inner N M` and an inner code.
* `Table.enumeration`, `Table.rigid` and `Table.requests` give an internal numbering of finite programs and the formula defining their successful bounded oracle runs. `principal_borel` proves that for every coded Borel function one real codes the entire predicate `tle M r (M.app f x)` on all pairs of reals. `ordinary_principal` proves the corresponding assertion for the tallies and ordinary Borel expressions.

## Remaining proof obligations

The first missing inner-model construction is a definable relativized constructible hierarchy inside each given membership model, with the input code, a verified inner inclusion and the internal ZFC proof. A fixed-base transfer cannot in general be invoked on a base that exists only in the outer model. To get eventual membership inward by the printed route still requires the degree-intersection Borel test, its internal determinacy and the corresponding cone-of-failures argument. In particular, a cone of failures of that intersection does not assert pointwise failure for every representative. The inner ZFC probability-algebra, Borel winning-strategy and counterplay argument also remains unproved. The principal membership code by itself does not prove the ideal laws for principal degrees or supply the cone implication. No ambient determinacy, transitivity of the given model or external completeness of its reals was assumed.

## Evidence

The pinned compiler is Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Mathlib lock and local revision are `56a005855ea17e0b0958f73ec801ae140b0a1679`. The new modules use the retained Lean imports without importing Mathlib.

* `final/receipts/manifest.json` lists each source and object, byte counts, SHA-256 digests, direct input object digests and theorem names. It points to the first verification manifest in `check/receipts/` and to the original frozen manifest. Its SHA-256 is `5a4ca5a342777badf07b3ddc3ead4e845e96b2f55ee05f204bc7521bf40fef86`.
* `check/receipts/` contains 44 new module checks. `final/receipts/` contains the next 13 and a complete named axiom audit. Each module has a dependency log, a strict compiler log with `-t0 -j1 -DwarningAsError=true`, and a separate named `leanchecker -v` log.
* `final/receipts/InspectOrdinary.log` prints the target at line 237, the ordinary statement at 271, the equivalence at 562, the cone graph at 596, the ideal transfer at 670 and the principal membership theorems at 721–736. The following 268 named theorem checks use only `propext`, `Classical.choice` and `Quot.sound`. These are Lean's metatheory. The model gains no choice axiom.
* `verify.py` is the historical first build driver from the 44-module stage and `verify_final.py` is the extension driver. The existing checks can be validated in place with `python3 {original-workspace-root}/IU824/ordinary/review.py` without rebuilding or replaying any proof. This also verifies the retained input closure with `warm.py`.
