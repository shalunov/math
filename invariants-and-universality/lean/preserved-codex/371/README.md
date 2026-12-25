# §3.7.1: Failure of the intermediate diagram

[The printed theorem and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Canonical-Equivalences.tex#L507-L607) (label `ce:thm:shani-filter`, TeX Git blob `1d028a0c2a0ed9245c28009f3adf898ee71ba9a0`) is formalized by [`InvariantsUniversality.ShaniFilter.failure`](src/IUShaniDiagram.lean#L39), with [`heightTwo`](src/IUShaniDiagram.lean#L25) for generic constancy modulo the target relation at height two.

At each finite height at least two, the Borel equivalence relation is equality of the actual filter on penultimate values; it extends the original tower equivalence. The identity has no generic factorization through any lower truncation. For every target equivalence relation and every pair of Borel homomorphisms satisfying the displayed generic agreement, the lower homomorphism factors through the next lower truncation by a Borel homomorphism on a Borel comeager domain. No regularity of the target relation's graph is required. This package does not claim the subsequent §3.7.2.

- [IUShaniFilter](src/IUShaniFilter.lean) supplies the exact existing filter, including the improper case, its Borel comparison, and the generic distinct-final-matrix inputs.
- [IULevel](src/IULevel.lean), [IUTruncate](src/IUTruncate.lean) and [IUSplit](src/IUSplit.lean) use the actual tower, truncations and increasing-index split.
- [IUCategory](src/IUCategory.lean), [IUResample](src/IUResample.lean) and [IUDiagram](src/IUDiagram.lean) prove nonfactorization, the simultaneous generic column restrictions, and the original lower factorization.

Use the explicit [source order](source-order.tsv) from the book's Lean directory with the pinned [toolchain](../../lean-toolchain) and [Mathlib lock](../../lakefile.toml). This is an isolated source lane, not an addition to the aggregate replay. Put only its pinned project modules and stock imports in its module search path. In particular, use the [import-narrowed §2.4.1 category source](../241/stock/IUBorelCategoryStock.lean) as `IUBorelCategoryStock`; do not substitute or load the wider same-name module. Use the [marked TauKU source](../../marked/TauKU.lean) once, with its [attribution](../../marked/PORTING-TauCeti.md). Both public dependencies are unchanged and not duplicated here.

[Source checksums](SHA256SUMS) · [Recorded compiler, kernel and axiom checks](verification.md)
