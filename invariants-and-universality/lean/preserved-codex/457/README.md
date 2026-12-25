# Invariants and Universality, §4.5.7: The first two jumps

[Printed corollary](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/transfinite.tex#L1288-L1308) · [Lean source](src/IUPrintedTwoJump457.lean) · [Public import order](public-order.tsv) · [Terminal check](receipt-final.txt) · [Signature check](receipt-audit.txt)

The source distinguishes the binary arrow for arbitrary Borel hosts between the actual first two jumps, the countable-palette arrow for any classifiable host carrying the first jump, and the exact simultaneous binary-family assertion. It uses the existing book package's base-universe literal-preorder pinning convention, not an arbitrary higher forcing-universe wrapper.

The exact source and separate signature audit both exited zero. The terminal log contains four linter warnings; this is not a warning-free claim. All three endpoints report only the standard axioms. Earlier 486 public dependencies are referenced in order, not recopied.

Recorded toolchain: Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Publication checked the exact source and original receipts; it did not rerun Lean.
