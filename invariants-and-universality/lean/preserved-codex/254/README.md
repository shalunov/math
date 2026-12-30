# A common point of positive sections, §2.5.4

[Printed statement and proof](https://github.com/shalunov/math/blob/3f2d0b875bfab4a08ce83d132bb51837d86d2012/invariants-and-universality/Source/Least-Supports.tex#L1248-L1322). The checked [`InvariantsUniversality.LeastSupports.IdealField.printed_254`](src/IU254IdealField.lean#L14-L26) uses the actual cell arrays and the columnwise finite-change relation. Separate [one-column](src/IU254IdealField.lean#L31-L39) and [ℕ-column](src/IU254IdealField.lean#L94-L102) heads are provided. From the stated invariant σ-ideal, Borel ccc and parameter-uniform Borel positivity hypotheses, arbitrary analytic positive sections yield one continuous injective map preserving and reflecting equality in every cell, and one point common to all resulting sections. There is no closedness, generic-input or preexisting common-point premise.

## Exact source selection

[Source order](source-order.tsv) selects the checked 48 project modules: 19 already-public sources, the exact [`IdealCategory`](donor/IdealCategory.lean) donor, 18 unchanged predecessor sources, and the 10 final sources (one is an audit-only file). The predecessor's extra `IU254PairRefinement` and `IU254Audit` sources were checked in its original archive but are not imported by this endpoint and are not duplicated here. All 18 selected predecessor sources match the stored final import-closure identities. The [final producer comparison](checks/auth.log) records all 20 original predecessor source/object pairs before selection; there is no object replay at publication.

## Original verification

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

* The original [final build records](receipts/build.tsv) report 10 strict compilations, zero warnings, and the [kernel receipt](receipts/kernel.log) reports 82 new declarations accepted by `Lean.Kernel.Environment.replay` over the already accepted inputs. The [endpoint stdout](receipts/09.log) and [full type/axiom stdout](receipts/10.log) preserve the resulting type and the 20 named axiom checks, using only `propext`, `Classical.choice` and `Quot.sound`.
* The original earlier [source-bound build](receipts/predecessor/build.tsv), [kernel](receipts/predecessor/kernel.log), and [axiom](receipts/predecessor/theorems.tsv) records attest the predecessor stages. Their receipts cover the entire original 20-module package. Only the 18 actual predecessors are selected here.
* Original unchanged source archives SHA-256: final `47d3717a2b7d922b70007de6bba8a6c36f164a27895018af889f3676fe1c9ee7`, predecessor `ee187a8d8db33532d8f03875bdaeb3410f55502dc295e964ebf48e34e65c3365`. The release contains normal sources and receipts, not the archives or compiled objects.
