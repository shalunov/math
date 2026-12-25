# Invariants and Universality, §16.2.6: Borel multilinear operations

[Printed theorem](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/Boundary-of-Universality.tex#L2871-L2878) · [Lean endpoint](src/CycleTheorem.lean) · [Statement crosswalk](CROSSWALK.md) · [Exact import order](modules.tsv) · [Compiler](logs/compiler.log) · [Kernel](logs/kernel.log) · [Axioms](logs/axioms.log)

`InvariantsUniversality.BorelCycles.borel_multilinear_operations` gives the Kunen equivalence whenever a higher-arity operation exists and unconditional universality for unary or empty signatures. It allows repeated and cyclic sorts and uses one standard Borel host and simultaneous sort maps at the same guest size bound.

All 22 proof modules have recorded trust-zero elaboration and targeted stock-kernel success. The included audit checks the terminal type and 481 declarations against the standard axioms. The 144 previously checked public inputs are used at their exact existing paths.

Toolchain: Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Publication verified exact source and recorded receipts without rerunning Lean.
