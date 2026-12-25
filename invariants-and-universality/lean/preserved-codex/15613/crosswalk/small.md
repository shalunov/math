# Corollary 15.6.3 · endpoint review

The statement appears on printed p. 302 (PDF page 317), lines 1213–1221, with proof through p. 303 at line 1268. The declaration is IU.Root.Ch17.JointGroups.Boundary.sharp_small in IU156Small. The assumptions are the same regular uncountability and clause (b) used in Theorem 15.6.1. Small.Lower quantifies over arbitrary groups of cardinality at most Λ as hosts, and guests of cardinality exactly Λ. The maps are injective group homomorphisms. No particular seed, splitting or successful test is a hypothesis of sharp_small.

* Small.exponent_three applies the alternating construction over F₃ and the public interval lemma. It uses a nontrivial triple to witness exact order three. Small.every supplies the direct-product argument for all exponents at least three. See every.md.
* In Small.exponent_four, the order-64 seed is fixed once. The two elementary abelian factors survive restriction of the power. In Small.odd_power, the order-p⁴ seed is fixed once for each prime. Its exponent is p for p ≥ 5 or 9 for p = 3. See two.md, truncated.md, split.md and split-lower.md.
* Small.rational uses the root proof inside the invariant span and uniqueness at the identity to obtain torsion-freeness. Roots quantifies over every positive natural number and every element. Splits exhibits an isomorphism to a semidirect product of two abelian groups.
* In the endpoint, class and exponent use Mathlib's Group.nilpotencyClass and Monoid.exponent. See small-class.md for conversion from the computed commutators and powers.

The auxiliary comments about minimal seed orders and impossibility of some splittings are outside the numbered conclusion. The unnumbered class-four discussion beginning at line 1270 is outside this endpoint.
