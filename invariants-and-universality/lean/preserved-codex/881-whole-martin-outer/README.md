# §8.8.1: Martin measure as an outer factor

[The checked theorem](seal/src/IU881MartinOuter.lean#L52) proves both [printed clauses](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1137-L1144). In the original internal ZF model under AD, the Martin-outer factor cancels in Rudin–Keisler comparison of all finite and countable lists. Every internal ultrafilter on the same full degree carrier between Martin measure and a Martin-outer product is Martin measure. The maps and tested subsets belong to the same model, with no Borel restriction on the intermediate ultrafilter.

The same source proves `IU881.Freeze.no_failureCode` from internal AD, ruling out the original singleton obstruction. This release does not count any downstream theorem separately.

## Original verification

* [Proof scope and dependency map](ORIGINAL-README.md), [original-file map](DELIVERY-final.tsv), and [the endpoint’s original strict and named receipts](seal/run/receipts/).
* [Original source-bound receipt index](Receipts.tsv) and [fresh named audit](seal/run/receipts/IU881MartinOuterAudit.strict): 121 original strict compiler and separate named kernel successes using Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The final theorem and the obstruction theorem use only the standard Lean axioms.
* [Original block-comparison prerequisite](blocks-predecessor/README.md) with its exact source and receipts. The complete new proof uses 784 immutable public project inputs, 42 actual block-comparison predecessors, and 925 pinned platform modules plus the stock Lean root import. No already public Lean source is republished.

Run `python3 verify-delivery.py` here to check the 396 final and 144 predecessor normal archive members. [Final delivery](DELIVERY-final.tsv) and [predecessor delivery](DELIVERY-blocks.tsv) map exact original receipts to ordinary file paths. Large text files are split at line boundaries, and original work-root prefixes in receipts can be restored with the recorded markers. All Lean bodies are unchanged. No compiler objects are included, and no new replay or hosted verification is claimed by the release.
