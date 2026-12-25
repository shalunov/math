# Invariants and Universality, §§4.6.2 and 4.6.3: Products and conditional bounds

[Printed corollaries](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/transfinite.tex#L1686-L1775) · [§4.6.2 Lean source](src/IUForestProduct462.lean) · [§4.6.3 Lean source](src/IUForestBounds463.lean) · [New order](new-modules.tsv) · [Public order](public-order.tsv) · [Kernel checks](evidence/kernel.txt) · [Axioms](evidence/axioms.txt)

The first result preserves the meager spectrum under a nonempty countable product of true Friedman–Stanley jumps, including the rank-zero Cantor comparison. The second gives the exact coordinatewise cut bounds and simultaneous attainment at the printed finite-coordinate hypotheses. Its one family of Borel kernels works before choosing the set of tests; the admissible rules and untouched coordinates remain unrestricted as printed.

Twelve new proof modules have recorded trust-zero Lean and kernel success. The separately included `Verify.lean` checks the terminal signatures and axioms. The 117 existing exact public imports are not copied.

Recorded toolchain: Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Publication checked the exact source and original receipts; it did not rerun Lean.
