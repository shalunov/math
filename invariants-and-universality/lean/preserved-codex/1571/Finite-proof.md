# A finite proof of the converse in Theorem 15.7.1

Suppose the threshold identity holds and the three fixed quantifier-free tests realize all finite diagrams in the variety. We construct H⁺ in another member of the same variety.

## Selecting eight indices

Order the points as

    a, b₀, c₀, b₁, c₁, …, bₙ₋₁, cₙ₋₁, d₀, d₁, …, dₙ₋₁.

For rows through the last c, put a one just at earlier b positions. In row dⱼ put zeros through cⱼ and ones after it. Whenever i < j, this gives

* zero edges from a to every bᵢ, cᵢ and dᵢ,
* one edges bᵢ cⱼ and bⱼ dᵢ,
* a zero edge cᵢ dⱼ and the triple ψ(a,cᵢ,dⱼ).

Color a pair of tuples by the truth values of all equations occurring in either pair formula. For triples use all equations in ψ. There are finitely many equations, even when the field is uncountable. Color each i < j by the combined seven colors in the preceding list. The finite Ramsey argument in [IU157Staircase](src/IU157Staircase.lean) selects eight homogeneous indices for sufficiently large n. Renumber them in increasing order and set

    x = c₀, d′ = d₁, b′ = b₂, c = c₃, d = d₄, b = b₅, c′ = c₆, y = d₇.

## The quotient of a triple power

Let M be this guest. We need a homomorphic image q of M³ with the following two properties.

1. For any equation in the relevant tests, suppose three corners of a rectangle of assignments satisfy it. In the fourth corner, if its two sides evaluate to s and t, then for every v we have q(s,v,s) = q(t,v,t) and q(v,s,s) = q(v,t,t).
2. Equality q(s,v,v) = q(t,w,w) implies s = t, and equality q(v,s,v) = q(w,t,w) implies s = t.

The first property concerns rectangles in which each variable depends on just one of the two directions, or is constant. The four assignments have coordinates of the forms (p,p,r,r) or (p,r,p,r).

* **Groups.** Quotient M³ by the central subgroup of triples (u,v,uv) with u,v central. In M/Z(M), which is abelian by the threshold law, every term takes equal increments along opposite sides of a rectangle. Thus s and t agree modulo the center, giving property 1. The subgroup equation gives property 2 by cancellation. See [IU157GroupQuotient](src/IU157GroupQuotient.lean).
* **Lie and associative cases.** Quotient the additive cube by the triples (u,v,u+v) in the two-sided annihilator. The operation descends since the kernel annihilates every element. Every product or bracket vanishes modulo the annihilator, so all terms have equal opposite increments there, including terms with fixed scalars. The two properties follow as for groups. See [IU157AddQuotient](src/IU157AddQuotient.lean).
* **Semigroups with zero.** Let r collapse the two-sided annihilator to zero and fix the other elements. Record the three reduced coordinates and, for every map e from M to the integers, the value e(u)+e(v)−e(w) on (u,v,w). These records form a homomorphic image since r(u)r(v) = uv. All products reduce to zero, so every term after reduction is constant or depends on a single variable. Agreement on three corners therefore gives r(s) = r(t). The signed evaluations cancel duplicated entries and distinguish single values. See [IU157SemiQuotient](src/IU157SemiQuotient.lean).

Each construction verifies the original identities in its quotient and in the square of that quotient. This step matters for an arbitrary subvariety.

## Combining two evaluations

Use the following samples of (a,b,c,d). Each output tuple is obtained coordinatewise by applying q to the first three samples and q to the last three, giving an element of the square of the quotient.

| Factor | First sample | Second sample | Third sample |
| --- | --- | --- | --- |
| 1 | (a,b,c′,d) | (a,b′,c,d) | (a,b′,c′,d) |
| 2 | (a,b′,c,d′) | (a,b,c,d) | (a,b,c,d′) |

The following table lists the color to preserve, the exceptional repeated input in each factor, and a factor that detects failed equations. A dash means all three inputs have the desired color.

| Test | Desired input | Factor 1 exception | Factor 2 exception | Detecting factor |
| --- | --- | --- | --- | --- |
| φ₀(ab) | ab | — | — | 1 |
| φ₁(bc) | b′c | — | bc | 2 |
| φ₁(bd) | bd | b′d | — | 1 |
| ψ(acd) | acd | ac′d | acd′ | 1 |
| φ₀(ac) | ac | — | — | 1 |
| φ₀(ad) | ad | — | — | 2 |
| φ₀(cd) | cd | c′d | cd′ | 1 |

For bc the three other corners are bc′, b′c, b′c′. For b′d they are b′d′, bd, bd′. For c′d they are c′y, cd, cy, and for cd′ they are cd, xd′, xd. Include the fixed a for triples. All three other corners have the desired color by homogeneity. Each exceptional input repeats in positions 1 and 3 or 2 and 3. Property 1 therefore preserves every true equation, while property 2 in the detecting factor preserves every false equation.

[IU157Atoms](src/IU157Atoms.lean) proves by induction that this equality of colors suffices for the full quantifier-free formulas. [IU157Converse](src/IU157Converse.lean) checks the seven rows. The resulting H⁺ contradicts weak internal exclusion.
