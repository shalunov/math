# Invariants and Universality, §16.4.4: Regressive operations

[Printed remark](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/Boundary-of-Universality.tex#L3697-L3718) · [Lean source](src/RegressiveOperations.lean) · [Recorded check and axiom output](receipt.txt)

The two endpoints are `InvariantsUniversality.Boundary.RegressiveOperations.printed_1644_countable_regressive_not_full` and `InvariantsUniversality.Boundary.RegressiveOperations.printed_1644_same_operation_counterexample`. The first constructs a countable universal operation for regressive guests and excludes countable full universality. The second starts with a fully universal operation at the given regular uncountable cardinal. Its actual eventually-periodic restriction has full size, contains every regressive guest, and omits an unrestricted guest on the same cardinal.

The single module imports only the five pinned Mathlib roots listed in the receipt. The corrected exact source compiled on Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; all four recorded axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The two endpoint statements and the imports were unchanged by the elaboration fixes. The release verified the original scope, source hash and recorded check without rerunning Lean.
