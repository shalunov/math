# Lean verification of the cut-polytope inradius

For every $n\ge 3$, the coordinates are the unordered edges of the complete
simple graph on $n$ vertices. A Boolean assignment may be constant. Its cut
vector has a one exactly on pairs with different values. The polytope is
the real convex hull of these vectors in Mathlib's Euclidean space.

## Statements

All six theorems are in namespace `DLP` in [Solution.lean](Solution.lean).

| Declaration | Claim |
|---|---|
| `signed_weight_cut` | For arbitrary real weights, a maximizing cut scores at least half the total weight plus the Euclidean weight norm divided by $2\sqrt 3$. Equality holds exactly for zero weights or a single triangle of equal absolute weights with positive product. |
| `inradius` | The closed ball of radius $1/(2\sqrt 3)$ centered at the all-halves vector fits. This is the greatest feasible radius over all centers. Every ball that fits with at least this radius has that center and radius. |
| `support_distance` | Every supporting hyperplane has distance at least the radius from the all-halves vector. Equality holds exactly for triangle normals and implies that the face is a facet. |
| `touching_facets` | A facet touches this ball exactly when its normal and level give a triangle inequality up to positive scaling. |
| `triangle_inequalities` | Every triple and every sign pattern $(u,v,uv)$, with $u,v\in\{1,-1\}$, gives a touching facet. The level is 2 for three positive signs and 0 otherwise. |
| `metric_facets` | Mathlib's metric distance to the supporting plane equals the support formula. The distance to the exposed face itself is at least the radius, with equality exactly for triangles. |

The definition of a facet requires the span of face differences to equal
the entire orthogonal complement of the normal. Positive ball containment
gives full dimension. The proof of the weighted inequality contracts a pair
of signs in both ways and inducts on a supporting vertex set. It obtains a
maximizer by finiteness. **The optional cubic-time algorithm, its operation
count and bit complexity are excluded.**

## Equality calculation on page 2

The original [research note](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/cut-polytope-inradius/The-inradius-of-the-cut-polytope.pdf#page=2) had a
scaling error in the equality sentence after Cauchy–Schwarz; the [current note](The-inradius-of-the-cut-polytope.pdf#page=2) incorporates the correction. At $V=3$ and
$d=3/2$, the two norms are $3$ and $d$. The proportionality factor is
$3/d=2$, not $3$. Hence $2|x_j|=2x_j^2$, so every nonzero entry has
magnitude one. The squared row norm would be the integer number of such
entries, contradicting $d=3/2$.

The formal proof keeps the general scale $V=3t^2$, $t>0$. For
$d=\sum_j x_j^2>0$, the merge inequalities yield

$$
\sum_{j\ne i}(2d|x_j|-3t x_j^2)^2\le d^2(2d-V).
$$

At $d=V/2$, each nonzero magnitude would be $t$, giving twice the
nonzero count equal to three. This proves the strict inequality in
`row_strict` and preserves the theorem and all equality cases.

## Reproduction and scope of checks

Lean 4.35.0 is pinned with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
./verify.sh
```

[Challenge.lean](Challenge.lean) defines six propositions independently of
the solution. [Audit.lean](Audit.lean) checks the twelve shared definitions
by reflexivity and assigns each proof directly to its independent type.
The verification script compiles each side in isolation with warnings
treated as errors, then checks the audit and replays the three modules
against their pinned imports with Lean's kernel. These three files contain
no admissions. Each theorem and audit assignment uses exactly
`propext`, `Classical.choice` and `Quot.sound`.

[CutChallenge.lean](CutChallenge.lean) is the separate statement file for
[Comparator](comparator.json). It imports only Mathlib. Its six intentional
`sorry` bodies specify the six goals under the same names as the solution.
No proof or audit imports this file. It can be built separately with
`lake build CutChallenge`. The local proof checks do not certify an
external Comparator or registry result.
