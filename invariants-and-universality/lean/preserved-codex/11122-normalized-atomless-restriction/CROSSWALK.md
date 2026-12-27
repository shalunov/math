# §11.12.2 · Restricting a probability away from its point atoms

IU11122.atomless_restriction in src/IU11122NormalizedRestriction.lean line 69 assumes the signed-cut carrier S, Rays V S c and an arbitrary Probability V.toSets S c η in the same IU16410.ZFCModel. It constructs B, R and g satisfying ResidualLaw. B is exactly the countable measurable set of points of nonzero singleton mass. R is the measurable difference S ∖ B. The map g on c takes a to η(a ∩ R). Its values are cuts, bounded by its total m = η(R). The restriction vanishes on each singleton.

* If m is the empty cut, g vanishes on every measurable event.
* If m is nonempty, the theorem constructs a graph h with Probability V.toSets S c h and Atomless V.toSets S h. For every a in c the cut h(a) is g(a)/m and is empty exactly when g(a) is empty. Only this branch asserts existence of a normalized probability.

This is the one-probability step for the atomless remainder in Geometry-of-Measure-Extensions.tex at line 1382, label geo:l:random, manuscript 6fcbf322f7427c66d562949b1380a8b2cf5c36c9. Atomless here is exactly IU11121.Atomless. No universal-null thinning, agreement, forcing preservation or numbered result is claimed.

## Construction in V

1. IU11122AtomEvents lines 15–54 handle the empty point set and, for a nonempty point set, use onto_of_small and signed_singleton to form a graph of singleton events on the model's omega. Its union is B. Sigma gives measurability of B and R. Lines 55–88 build the intersection graph and its composition with any increasing event sequence, preserving its union.
2. IU11122ResidualMeasure lines 14 and 33 give the full restriction specification and construction. Composition uses graph witnesses in V. The codomain consists of all cuts in a power set of the internal ratio universe. Disjointness survives intersection with R. The continuity clause uses the graph constructed in step 1. Each singleton either loses its point or already has zero mass.
3. IU11122RatioDivision defines the literal product graph of internal ratio codes using NatMul. The guarded DivideTest admits r exactly when it is a positive rational and some positive rational s outside m has product r·s inside the numerator cut. Theorem division_strict proves the equivalent strict-witness form via roundedness. The quotient is formed by internal separation.
4. IU11122DivisionCut proves properness, roundedness, downward closure, uniqueness and the zero criterion. Equivalent product representatives are handled by cross multiplication. IU11122DivisionUnit uses the internal grid at denominator (A+1)d for a member p/d of m. Its index exceeds A, allowing the lower and upper grid witnesses to prove every A/D below 1 belongs to m/m. Strict crossing excludes every A/D at or above 1.
5. IU11122DivisionSummands eliminates virtual zero summands when the actual summand cuts are nonempty. Two quotient members admit a common multiplier by taking the smaller of the two positive rational upper bounds. IU11122DivisionAdd rescales the literal sum witnesses in both directions, handles zero summands separately and transports the existential product test through the increasing cut union.
6. IU11122NormalizedRestriction lines 15 and 36 select the quotient graph over c and verify every Probability clause for nonzero m. Its internal Atomless property and exact null-event equivalence follow from the quotient zero criterion. The final theorem supplies the restriction and both cases from the original η.

## Verification and custody

The original predecessor manifest has SHA-256 f97c1953ce21ef21875e434b7f36479dc7a5db81d31d845dcc522e849f8ea307. All three predecessor source blobs match shalunov/math 767683409ca31790251085fee435ed1f439578a3 at invariants-and-universality/lean/preserved-codex/11122-countable-point-atoms/src/. The direct import IU11122CountablePointAtoms has Git blob 859f4968944c9c7db84bd390a653dd3491713288.

receipt/inputs.tsv gives all 300 frozen providers. receipt/order.txt lists 291 reachable providers and eight new modules. receipt/new.tsv records all new sources, objects and direct imports. Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 are pinned. Strict compilations use trust zero, fatal warnings, kernel type checking and both implicit options disabled. Each object has its own named leanchecker replay. The three audits bind their stdin and final object. The axiom inventory covers 47 declarations including 27 theorems and every ResidualLaw field. No axiom outside propext, Classical.choice and Quot.sound occurs.

The portable archive includes the original receipt/manifest.tsv and a separate INDEX/members.tsv for the portable originals. Compiled objects, predecessor source bytes and stock caches are omitted with their recorded identities preserved.
