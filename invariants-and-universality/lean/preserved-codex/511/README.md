# Invariants and Universality, §5.1.1: Replacing classes

[Printed theorem](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/Independent-Classes.tex#L32-L109) · [Lean endpoint](src/ReplacingClasses.lean) · [Source order](order.txt) · [Compiler records](source-checks.tsv) · [Endpoint types](receipt/endpoints.txt) · [Axioms](receipt/logs/ReplacingClasses.log)

`IU.Ch5.replacing_classes` constructs the Borel simultaneous replacement of the specified classes in one countable reference model. Its isomorphism test is exactly equality of the substituted multisets at each selected type. It gives both the individual jump reduction and the product for several types of infinite multiplicity. The Lean statement uses the book's explicitly equivalent finite-rectangle formulation of separated types. The archive does not separately reprove the preliminary Stone-space argument for that reformulation.

The 28 proof modules use pinned stock packages, not other book modules, and all have recorded compiler success. The three terminal axiom reports use only the standard trio. Keep this package's `src/` separate to preserve its exact module names.

Recorded toolchain: Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Publication checked the exact source and original receipts; it did not rerun Lean.
