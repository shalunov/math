# §16.3.1 — Exact transfer

[Printed statement and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3133-L3177). The main declaration is [`IU1631.exactTransfer`](src/ExactTransfer1631.lean#L101). It proves the ordinal-name partition correspondence and exact ascent and descent, including equality of the attained list and family numbers, the unrepresentable case, and noncollapse for ground cardinals at least κ. The statement uses arbitrary prescribed systems and the original finite-table specialization, with the density/antichain criterion and the ccc corollaries for Boolean algebras and forcing orders.

The forcing statements use the book's fixed Boolean-valued W-name interpretation. This package does not construct or assert a transitive external generic extension.

## Sources and verification

The sixteen files in `src/` and the axiom driver are exact checked source. The original [source order](source-order.txt), [source-bound check records](checks.tsv), [main compiler and kernel report](receipts/ExactTransfer1631.log), and [axiom report](receipts/Audit1631.log) are preserved. All sixteen new sources passed stock Lean 4.35.0 with trust zero, explicit binders and warnings as errors, and passed named `leanchecker` replay. The axiom reports list only the standard Lean trio. [Toolchain pins](pins.tsv) identify the exact Lean and Mathlib revisions.

Use the unchanged public inputs by their paths and Git blob hashes in [`public-order.tsv`](public-order.tsv) and the pinned upstream [source order](source-order-1632.tsv), not by importing an unrelated file of the same basename. These manifests refer to files at the repository root; sources already published there are not duplicated in this package. Compile the public modules in the recorded order before the new modules in `source-order.txt`; the source and receipt files are preserved here without compiled objects or original execution scripts.
