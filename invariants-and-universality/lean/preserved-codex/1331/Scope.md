# Printed statement and Lean crosswalk

[Theorem 13.3.1 and conventions, lines 3045–3073](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3045-L3073)
and [the ordinary moment formula, lines 3096–3102](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3096-L3102)
use the same Polish topology and Borel laws throughout.

The endpoint in `IU1331ContinuousTests.lean`, lines 27–86, is a single
`List.TFAE` in the printed order. It takes a Polish topological space
with its Borel measurable structure and a setoid `E` with measurable
graph. `CompactQuotaLaw μ ν` is the public subtype of countably additive
Borel probabilities on the product with the two prescribed pushforwards
(`QuotaCoupling.lean`, lines 24–25, 41–42). Its name imposes no compactness
on X. The real score is the mass of the graph. Membership in an
`IsGreatest` set supplies an actual admissible coupling.

| Clause | Location in endpoint | Exact condition |
|---|---|---|
| (1), lines 3061–3062 | 33 | `HKLColoring.Smooth E` is a measurable classifier into ℕ → Bool with agreement equivalent to E. |
| (2), lines 3063–3064 | 34–37 | Every pair of marginals, any index type in an independent universe, a bound for each continuous function, arbitrary real targets and a feasible coupling. The attained maximum is over `scores`. |
| (3), lines 3065, 3072 | 29–31, 38–43 | The metric d on X² is fixed before the equivalence and induces the specified product topology. Both marginals, all Lipschitz constants L, all nonnegative bounded tests and a feasible zero integral are quantified. |
| (4), lines 3066–3067 | 44–48 | The two marginals are the same probability with null singletons, the atomless condition on a Polish Borel space. H is compact and feasibility and attainment both use mass one on H. |
| (5), lines 3068–3070 | 49 and `IU1331SignedValues.lean` 21–42 | `ContinuousPrices` quantifies over the full families of (2). Only equality of the physical supremum and ordinary infimum is required. |

## The ordinary-price calculation

The definition `prices` takes the unrestricted supremum of the integral
of the indicator plus the finite signed sum, then subtracts the target
sum for that same multiplier. A finite tuple on J extends by zero to
`I →₀ ℝ`. Conversely, its finite support supplies J. Dropping coordinates
whose coefficients vanish changes neither sum. The zero multiplier is included.

* `signed_integral` and `prices_eq_signed_values` in
  `IU1331SignedValues.lean` (48–76) translate the displayed integral to
  the split public formula. The calculation works pointwise for every
  coupling and multiplier, then identifies the complete sets of prices.
* In `IU1331OneMoment.lean` (22–69), `single_zero_value_sets` specializes
  to equal marginals, one bounded continuous test F and target zero.
  It identifies the physical score set and shows that the lifted singleton
  prices equal the range over all real a of
  `supₚ (p(E) + a ∫ F dp)`. That range equals the public
  `E0Converse.oneZeroMomentOrdinaryValues` exactly. Both singleton index
  types use evaluation at the unique index and the inverse witness
  `Finsupp.single j a`. This includes negative, positive and zero slopes.
* `single_zero_of_continuous_prices` (74–84) substitutes these identities
  into (5). The proof takes no optimizer, minimizing slope, or maximizing
  unrestricted plan. The only coupling required in the hypothesis is
  a feasible one. In particular it does not infer a minimum from an infimum.

## Public proof dependencies

The pinned transport README and source declarations give separate implications.
The pinned Lean tree contains no joined five-way endpoint or direct identification
of the full-family price values with the scalar public set. All modules below
are under `invariants-and-universality/lean/transport/`. Their exact blobs
are in `public.tsv`.

* (1) → (2) and (1) → (5) use
  `SmoothAgreement.smooth_agreement_attains_and_has_exact_ordinary_moment_dual`
  (line 202). Its attained score and greatest lower bound supply the two
  conclusions separately. Zero gives a member of the price set for the
  conditional real infimum. This step never needs a minimizing price.
* (2) → (3) → (4) → (1) use the `E0CompactConverse` specializations at
  lines 655, 625 and 564. The unit Lipschitz constant occurs in the
  compact distance specialization of the unrestricted (3). The converse
  uses compact nonattainment.
* (5) → (1) uses the new continuous singleton bridge followed by
  `E0Converse.smooth_of_exact_ordinary_prices_for_one_lipschitz_zero_moment`
  (`E0OrdinaryConverse.lean`, line 415). Its test is continuous in the
  original topology. An auxiliary metrization of X supplies the metric
  argument of that public converse. It leaves d in (3) fixed. The price
  obstruction is distinct from the compact nonattainment witness.
