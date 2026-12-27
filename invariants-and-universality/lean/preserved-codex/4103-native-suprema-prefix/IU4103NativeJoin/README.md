# Invariants and Universality, Corollary 4.10.3

Checked independent result and conditional geometric join. The whole corollary remains open.

## Text and source identity

The manuscript is shalunov/math at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, under invariants-and-universality/Source.

* transfinite.tex, blob fc454b516fbc30a9249f198e884834b05e649cd6, lines 2128–2133 and 2195–2282. The statement and proof of tf:adattain occupy 2259–2282.
* prologue.tex, blob 640d1fd73a3cbbf6ce75652e1e5643915d02ebc3, lines 204–279.

The build pins are from public main at 1c0e64a049f92c85189bf3eb685820ef40514e41. All 78 imported public source blobs match the later main 27b75c50b23f008fcf8b1ded20fe73a5fc588121 too. Its invariants-and-universality/lean/Recent-coverage.md is blob 22d7a708efec764de0224daf5b23568f3bbc1e3e. The source of IU4102 is unchanged at SHA-256 a85012e73828479b19f44b5d47f043a1c5eb90c3e3262c5cfc68e53e7e1c01c3.

## New results

IU4103.supIsOrdinalSupremum identifies IU4102.sup with the least upper bound in the model's ordinal order. IU4103.supremumTablesExist constructs one internal graph of these suprema and one of the corresponding order types of the tails, both on the full internal power set. The empty observation gives the empty cut and the full residual a.

IU4103.capCompressionAtSupremum proves that after adding the finite cap for a small set, reachability is equivalent to actual attainment of the stage endpoint with that cap. The proof invokes the published compression and truncation at the last block. IU4103.optimalCappedFamily uses the published recursion to give a single internal graph from all finite cap lists to admissible vectors minimizing all residuals subject to those caps. IU4102.Native.towerRowMono now supplies the monotonicity step from the actual ladder and tower. The original recursion and AD proofs remain unchanged.

IU4103.simultaneousOrdinalAttainment needs neither an extra monotonicity assumption nor any geometry. It gives one admissible j and internal graphs J and D. For every internal U and d, D takes U to d exactly when U is a subset of theta, d is an attainable cost there and d is at most every attainable cost. Both alternatives use the actual model predicates. In the first case only the distinct exceptional observed T need be countable. In the second, theta is countable and the set of triples is well-orderable. The proofs need no additional restriction on theta and even omit the unused ordinal-theta and positivity premises.

IU4103.prefixProgramExists constructs a model graph F for any supplied P. Its arguments are all admissible j, its values the actual coordinate relations K. These are formed using the model's schemes. IU4103.PrefixProgram.intersection identifies their intersections with the exact prefix at the printed supremum. IU4103.PrefixProgram.restrictedUpper gives the interval bound for any pair of observations S,T under native prefix geometry, including the empty and reversed cases. IU4103.PrefixProgram.programUpper gives legality and every observation upper bound for the same output. It selects no injections or representatives across classes.

IU4103.simultaneousPrefixProgram combines these constructions. For each P the output K is fixed before the classwise statements. IU4103.simultaneousOfNativePrefix gives the printed simultaneous conclusion conditional only on the geometric input in addition to the relevant original hypotheses.

## Remaining input

For arbitrary V with its given membership relation, ZF V, omega w, AD w, ord a, nonempty a, an internal embedding of a into w, ladder w a L and tower w a L C E Q, the missing input is the existence of P in the same V satisfying IU4103.PrefixGeometry Q a P. It must give a family on a of equivalences on the top row, separating at the top, and the forward restricted-class injections for every internal pair of ordered cuts through a. The exact fields are in IU4103Proof/IU4103Interval.lean and the printed audit. No lower-bound canonization is needed for this direction. The later published IU4102.Native.actualPairedAddressRun construction still takes a logical plan. The global physical geometry is the separately owned 4.10.2 input. No unconditional IU4103.simultaneousAttainment is claimed.

## Archive and checks

Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc, stock Init only. No Mathlib imports are needed. The enclosing project pins Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

* IU4103Proof contains the original 68 published files, including original.log, final-delta.log, manifests and release.sha256. Its DELTA.md describes the earlier state before the public tower monotonicity result.
* IU4103NativeJoin contains the six new modules in src, 27 public dependencies in imports, build-order.tsv, public-source-pins.tsv, public-receipt-pins.tsv, native-results.tsv, and the original receipt and source records for IU4102Occupied in upstream. Paths in native-results.tsv are relative to IU4103NativeJoin. For the upstream OCCUPIED-RESULTS.tsv record, the non-audit source is in imports, and the other source and logs are in upstream. Object hashes document the build. No object files are required for source distribution.
* The 51 existing public dependencies used the prior workspace objects. The original proof sources were never recompiled. The 27 added public imports were compiled in the order of dependencies.txt, recorded in logs/dependencies.log. A preliminary leanchecker --help invocation started a default scan instead of displaying usage. It was stopped without a named receipt and its coverage is unknown. Only the separate named checks on the six new modules are counted.
* check-new.sh records each new source, object, compiler flags and stock kernel check. logs/IU4103NativeChecks.strict.log contains the raw telescopes and axiom output. logs/axioms.log is its extracted axiom list. logs/fresh-import.log is a separate fresh compiler process importing the audit. The 22 new and five upstream declarations use only standard Lean axioms. No full dependency replay is claimed.
* From the unpacked root, sha256sum -c SHA256SUMS verifies the delivered files. Within IU4103NativeJoin, python3 audit.py checks the preserved new receipts without compiling. In a separate clean build tree, the original check.sh and check-delta.sh in IU4103Proof describe the prerequisite order. With those objects present, use mkdir -p obj in IU4103NativeJoin before bash prepare.sh and bash check-new.sh. Preserve the supplied original logs.
