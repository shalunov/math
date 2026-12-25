# Invariants and Universality, §9.4.1: Marked-roster classification

[Printed theorem](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/marked-roster.tex#L14-L23) · [Lean source](src/IU941.lean) · [Printed scope](Scope.md) · [Public source order](public.tsv) · [New source order](order.txt) · [Kernel checks](evidence/kernel.log) · [Endpoint axioms](evidence/IU941.log)

`InvariantsUniversality.MarkedFreeze.printed_9_4_1` gives all five clauses on the actual marked-roster degrees: compact closure under the nonempty countable products in the proof, the pointwise-countable comparison obstruction, orbit and non-Archimedean restrictions, the exact classifiability and PCP* spectrum, and the product boundary. The nullary unit is not asserted to be a marked-ideal degree.

All eight new proof modules have recorded successful trust-zero compilation and stock kernel replay. The endpoint reports only the standard axioms. The 200 existing exact public dependency modules are referenced, not recopied or altered.

Recorded toolchain: Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Publication checked the exact source and original receipts; it did not rerun Lean.
