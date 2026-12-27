# §8.9.1 Ordered matching — conditional assembly

This delta proves a conditional version of the original equivalence and a necessary obstruction to any counterexample. The unconditional numbered theorem remains open.

The print reference is shalunov/math at `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, `invariants-and-universality/Source/InvariantChoice.tex`, Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`. See lines 1369–1378 for the statement and 1450–1503 for the proof. Lines 1478–1482 use the arbitrary-outer-law matching result to obtain a computed row before making the distinctness argument.

## Checked results

The three declarations in `IU891.Ordered` share the original arbitrary `IU823FO.Model` and internally finite `Word` data.

* `matching_or_noComputedInput` derives either the canonical matching or the exact remaining row witness from AD and the given realization. This applies all three previously checked exclusions to the actual alternatives.
* `realized_obstruction_of_not_matching` proves that failure of the equivalence implies AD, the same-model failure code, and a realization with no matching and with the full `NoComputedInput` witness. In particular the original ordered section law stays available with that very map.
* `ordered_matching_of_no_failureCode` proves `(IU823FO.AD M → ¬ IU881.Freeze.failureCode M) → OrderedMatching M`. Sufficiency uses the original forward proof. Necessity uses the alternatives and the same-model failure-code client. The extra argument is explicit.

The target inside the last implication uses the full outcome laws. It retains distinct random entries, each source-to-target Turing parameter inequality, a source category block for every target category block, and both strict opposite-type order constraints.

## Remaining row problem

One direct sufficient step is to prove, for the original model, words and map, `IU823FO.AD M → IU891.Realizes M W.outcomes W.full T.outcomes T.full F → ¬ IU891.Ordered.NoComputedInput W T F`. The global same-model AD exclusion of the failure code would also suffice.

The law in this witness compares each fixed degree event with an ordered prefix followed by the final random block. The prefix set can depend on the event. Countable completeness permits intersection for an internally coded countable collection. It gives no intersection over all degree events. The fixed-section image law used by the §8.7.3 support analysis therefore cannot simply be applied at one chosen prefix. The paired-row supplier argument requires positive computation of a shared row before the two independent outputs can be tested. The missing step is already the existence of a computed row for one output. No conclusion about that existence or the general failure-code exclusion is assumed in the counterexample result.

## Verification and provenance

* `receipts/coimport-complete.strict` records the actual imported definitions, full word law, match fields, realization fields, witness and theorem signatures before assembly.
* `src/IU891Assembly.lean` and `src/IU891AssemblyAudit.lean` are the two new modules in build order. Each has its own original `.strict` and `.kernel` receipt for stock Lean 4.35.0, compiler trust zero with warnings as errors, then named kernel replay by leanchecker. The audit prints all three types and their transitive axioms.
* `evidence/source-order.tsv` binds the new sources, object hashes and receipt hashes. `evidence/module-order.tsv` gives the 4,070-module dependency order from the installed Lean objects, with duplicate direct imports coalesced. `evidence/import-order.tsv` pins the 764 retained public project modules to shalunov/math plus the Mathlib definability import. It includes source and object digests. The preexisting IU823Scope linter setting applies only to that retained provider. Neither new module uses it.
* `evidence/constant-uses.txt` records the transitive constant checks from the conditional theorem. `evidence/axioms.tsv` records the audit results. Each closure contains only propext, Classical.choice and Quot.sound.
* `pins/` includes the original toolchain and Lake pins, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, and input marks. Existing providers were reused unchanged. The archive carries the new source and receipts, plus references to the frozen closure.
