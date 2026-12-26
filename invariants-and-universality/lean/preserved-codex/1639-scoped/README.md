# §16.3.9: conditional three-level group-variety calculation

The checked scope follows the [original three-level statement and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3500-L3563). It is not a closed formalization of the relative-consistency theorem.

* [`IU1639.all_varieties`](src/Rows1639.lean#L42) checks the simultaneous exact attained internal and arbitrary joint numbers 1, ℵ₃, ℵ₄ for the corresponding three classes of group identities, assuming the printed three powers, the ladder system, and the exact ordinary binary square number.
* [`IU1639.cohen_step`](src/Extension1639.lean#L31) proves the native Boolean-name power and spectrum calculations in the actual Cohen regular-open algebra, including the family minimum below each positive condition and the checked ladder and cardinal retention. The ground arithmetic, universal graph and ladder inputs remain explicit.
* [`IU1639.add_section_lower`](src/SectionLower1639.lean#L61) checks the lower bound for actual Boolean section models and covering data at the stated hypotheses. It is not a generic-model translation for all newly named guests.

The actual §16.3.5 preparation and the interpretation needed for the full printed statement are not supplied. The original package (SHA-256 `2494c52137bdce435959657170bce894f67edb230858d553a1a321c651468b5c`) records [43 strict and 43 named-kernel checks](receipts/checks.tsv) and an [axiom audit](receipts/Audit1639.log). The [repository source order](public-replay-order.tsv) selects 280 exact existing public inputs and these 43 original files without duplicating donors. Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; no publication-time build.
