# A.4.2: Arithmetic-limit comparison after one jump

[`IUA42.appendix_A_4_2`](src/IUAppendixA42.lean#L16) formalizes the [numbered result](https://github.com/shalunov/math/blob/3f2d0b875bfab4a08ce83d132bb51837d86d2012/invariants-and-universality/Source/edition-xi-one-jump.tex#L29-L39). For a Borel Turing-invariant map with every finite iterate below it on a cone, one ordinary jump computes the effective join of all finite jumps. The proof gives the finite trace programs, cofinality and conditional strictness for the arithmetic-limit comparison.

Each finite hypothesis may have its own cone; no uniform indices, monotonicity, or AD are additional premises. The effective join is realized on a common cone, with one trace index for each finite prefix. The additional pointed-tree development is outside this numbered release.

## Verification and replay

Original independent empty-kernel replay also checked the expanded equation and comparisons. The original export audited this numbered dependency closure. See [verification](receipts/verification.tsv) and the [exact source order](receipts/source-order.tsv). The latter lists all 75 production modules. 39 are reused at immutable public revisions; a dot marks this checkout.

Use stock Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with the monograph’s Lake lock. Load the listed sources in order, checking the input digests. Compile with `lean --trust=0 -DautoImplicit=false -DwarningAsError=true` into an output directory first on `LEAN_PATH`, preserving the listed module names (use slashes for dotted names). Run `leanchecker -v IUAppendixA42` against those objects. No compiled objects are included here.

The unchanged Mathlib-adapted source retains Mario Carneiro’s copyright notice. The pinned Borel determinacy and Steifer imports reuse the monograph’s preserved sources; the LeanPool license is included unchanged. The two tapes supplied to the Steifer inputs remain the checked native ones.
