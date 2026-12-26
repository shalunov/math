# Corollary 15.7.2 · Model companions and interval obstructions

[The single endpoint](src/IU157ModelCompanion.lean#L45) is
`IU.Root.Ch17.JointGroups.Boundary.Olive.model_companion_interval_test`.
It proves all three assertions of [the printed corollary](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L1419-L1456), together with the completeness assertion from its proof. The [line crosswalk](crosswalk.tsv) identifies the scope.

The theorem quantifies over all sets of identities for groups, Lie algebras over any fixed field, nonunital associative rings, nonunital associative algebras over any fixed field, and semigroups with zero. It uses the original five threshold laws and classes from §15.7.1.

## Reading the statement

Write S for the model companion T*. For each variety V, [CompanionConclusion](src/IU157ModelCompanion.lean#L25) quantifies over any universal T whose nonempty models are exactly V and any S satisfying [SemanticModelCompanion](reuse/IU157Companion.lean#L30). The equality `classOf T = V` expresses that T axiomatizes the specified variety in the original language. The companion hypothesis gives embeddings both ways into models of the other theory, and upgrades each embedding of S-models to a Mathlib elementary embedding with the same function.

[CompanionClaims](src/IU157ModelCompanion.lean#L17) states the following.

1. Whenever ℵ₀ ≤ λ ≤ κ and the language has size ≤ λ, the internal embedding universality number of T equals the elementary universality number of S. Guests have size ≤ λ and hosts have size ≤ κ. The saved cover theorem preserves the family index type in both directions. The numbers are infima of the cardinal bounds on covering families in the universe of bundled models.
2. Failure of the threshold law gives `StrongQF (classOf S)`. All finite diagrams extend into S-models by embeddings preserving quantifier-free formulas. Every S-model satisfies the universal base theory, so H is still forbidden.
3. Validity of the law gives `¬ WeakFO (classOf S)`. The tests here have arbitrary Mathlib first-order syntax. Their arity and formulas are fixed across the finite diagrams. There is no restriction on the cardinality of the language, field or theories in this assertion.

The extra conjunct `S.IsComplete` follows by extending a direct product containing both models and using elementarity. One-element models give consistency. The [audit](receipts/audit.log) unfolds the definitions and prints the types and axioms of the central declarations.

## Why the arbitrary-formula argument works

The proof uses a finite argument in place of the printed forcing construction. It works over the whole companion and does not restrict the scalars.

* [IU157Local](src/IU157Local.lean) applies the checked existential-equivalence theorem for S. It exposes each formula as a quantifier-free matrix with a finite witness block, uniformly in all S-models.
* [IU157Profiles](src/IU157Profiles.lean) assigns a tuple the set of truth vectors of the matrix's atomic equations attainable by varying the witnesses. This set is a finite color. Equal profiles let us match a particular successful vector, including every failed equation.
* In each of the two quotient factors from §15.7.1, an exceptional repeated input can require an extra corner of a rectangle. [IU157Fill](src/IU157Fill.lean) supplies that corner separately for every witness variable. A Mal'cev term works in the group and additive cases. For semigroups with zero, work modulo the annihilator and prescribe the missing reduced value to be y if z and w have the same reduction, and z otherwise. All products reduce to zero. This retains the original quotient map, cancellation and separation properties.
* The old `Mixer.join_color` now applies to the tuple including the witnesses. The factor detecting inequations uses the same repeated witness twice. This proves inclusion of the reference profile in the output profile. The quotient square belongs to V and embeds into an S-model. Transport the quantifier-free matrix along that embedding, then apply the existential equivalence in the target S-model.
* [IU157Positive](src/IU157Positive.lean) applies the original finite staircase theorem to the two pair profiles and the triple profile. Its seven rows use a single quadruple of output blocks and one target model, with separate witnesses for the seven formulas. This produces H⁺, contradicting weak exclusion.

The endpoint discharges the auxiliary filling property in all five cases. It takes no forcing, extrapolation, cardinal-arithmetic or unresolved mathematical premises beyond the printed hypotheses.

## Original verification and unchanged providers

[Exact order and source owners](source-selectors.tsv) pin all 277 proof modules. The first 252 select unchanged public modules at the original repository revision. Another fifteen select the exact unchanged donor modules now published in [§15.7.1](../1571/README.md). The final ten select the three saved modules and seven new modules published here. The [compatibility patch](companion.patch) documents the two syntactic changes already present in the exact checked companion file; no proof source was changed for publication.

The original [strict check](receipts/strict.log), [named kernel check](receipts/named-kernel.log), [terminal replay](receipts/terminal-kernel.log), and [axiom reports](receipts/axioms.log) document stock Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and only `propext`, `Classical.choice`, and `Quot.sound` for the whole theorem.
