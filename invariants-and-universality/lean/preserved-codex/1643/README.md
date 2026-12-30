# Fixed and moving outputs (§16.4.3)

[Printed corollary](https://github.com/shalunov/math/blob/3f2d0b875bfab4a08ce83d132bb51837d86d2012/invariants-and-universality/Source/Boundary-of-Universality.tex#L3663-L3674) · [Exact checked theorem](src/IU1643Result.lean#L60-L78) · [Original verification](receipts/checks.tsv)

`InvariantsUniversality.FixedMoving.fixed_and_moving_outputs_syntax` proves all three displayed clauses: the exact singular-radius obstruction to Sierpiński universality; the bounding-number criterion and attaining list size at strong-limit ℵω; and both nonimplications in ZFC on the printed infinite-cardinal scope, with the positive transfer at κ^ω=κ.

The fixed-output comparison is equivalent to the ordinary same-carrier Sierpiński notion with separate input maps. The moving-output comparison uses one injection on both inputs and the output. Both syntactic nonprovability claims follow by soundness for the usual classical first-order ZFC axioms in the actual coded set interpretation, with checked counterexamples at ℵ₀ and ℶω. No separate model-existence or LMSW hypothesis is asserted for those infinite-carrier conclusions. The stronger uncountable fixed-to-moving separation is conditional in this source.

The proof's separate forcing discussion is not fully formalized. [The checked GCH/Hechler construction](src/IU1643Result.lean#L37-L56) gives the actual proper transitive generic extension and the displayed power and domination witnesses under ambient GCH. Full ZFC satisfaction of that extension and the interpretation of the internal decoder criterion there remain open. The earlier ordinary checked components are retained unchanged.

## Original verification

Thirty original added sources passed strict trust-zero compilation and separate named kernel replay. [Public inputs](inputs/public.tsv) and [supplement](inputs/supplement.tsv) select 243 unique unchanged public source providers by Git blob. The original [module receipt](receipts/checks.tsv), [axiom table](receipts/axioms.tsv), and [command transcript](receipts/commands.txt) are bound to the exact source. The command transcript only removes the original build-root prefix; its unmodified SHA-256 is `1fc01f518ea972dbc176bfc7848d886502f71298fd091a6d75ee691046b5f432`. Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The original 657,714-byte archive passed all 170 member checksums (SHA-256 `3eabcfa757f5fd84fcb7328ae31c763506f7e249ee78b6d0ee51d470b8eb557c`). No compiled objects or private custody records are published.
