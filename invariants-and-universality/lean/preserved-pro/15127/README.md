# Invariants and Universality, §15.12.7: A single Horn law separates the two classes

[Printed theorem](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/Boundary-of-Universality.tex#L2407-L2427) · [Lean endpoint](src/IUPrinted15127ExactOneHornD8AllClausesFromOriginalModelData.lean) · [Source order](order.tsv) · [Public dependency pins](donor-order.tsv) · [Recorded audit](receipts/lower-audit.log)

`printed_15_12_7_exact_aleph_three_from_indicated_model` proves the law in the dihedral group, gives the order-32 central-product countermodel, and proves that the least *internal* host-family size for guests of size at most ℵ₂ is ℵ₃ in the model indicated in the book. The actual one-interval data and cardinal equalities are explicit. This is the numbered result **in that model**, not a construction of the separately printed forcing model. The package separately proves equality of the group identities.

The import order lists twelve checked ordinary source files, five exact public donors (use the existing paths in the donor manifest), and three small audit modules. Recorded successful compiler and audit output uses only standard axioms; there were recorded nonblocking lint warnings.

Recorded toolchain: Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Publication checked the exact source and original receipts; it did not rerun Lean.
