# Finite detection in ZF + AD

## Joint conclusion

The sole new declaration is `IU8101.FO.printed_finite_detection_8_10_1` in `src/IU8101Printed.lean`. It instantiates two previously checked theorems at the same arguments. See `final/Expanded.raw` for the joint proof, both imported signatures and the expanded predicates read from the compiled environment.

The reference is *Invariants and Universality*, shalunov/math, manuscript revision `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, `invariants-and-universality/Source/InvariantChoice.tex`, Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`. The section begins at line 1514. The label is `inv:t:detect`.

## Lines 1515–1524 — One carrier

For arbitrary `M : IU823FO.Model` and `ad : IU823FO.AD M`, give one `p : IU8101.FO.CBER M X Dm C R E`. The quantified objects are in this model. As in the original chart, a Polish input is presented by the internal graph of spaces, comparisons for compatible complete metrics, rounded dyadic distance cuts and dense sequences. Completeness applies to the model's Cauchy sequences. The presentation supplies nonempty factors. The input family consists of equivalence relations on those factors with Borel graphs on their original squares and countable classes. Countability asks for the existence of an internal listing at each individual point. A simultaneous Borel enumeration is constructed in the shared earlier work. This is the internally presented formulation and does not include a conversion from bare topology objects.

Both projections use the same `Part M X I` arrays, `Q M X E I` arrays of actual classes and coordinatewise `q M X E I`. Take I equal to the model's omega for the entire product or `initial M h.v` for a prefix. Equality of q values permits changing all coordinates within their classes at once. The restriction is `rest M I`. The original `q_rest` identifies restriction before and after taking classes. Category uses `Lift`, membership after applying q. Probability uses `pullQ`, the internal subset of Part with that same membership test, as proved by `pullQ_spec`. The full topology is `piChart`. Category's `HeadBorel` uses the finite `product` chart and probability's prefix events use `piChart`. The shared `bounded_chart` gives their Borel equivalence on this very prefix. Internal zero and nonstandard finite lengths are included.

## Lines 1526–1542 — Category

* `Category.AllCovered` ranges over every internal subset U of Q whose lift is meager. The product ideal is equivalent by `ProductSpace.small_cover` to containment in an internal sequence of closed nowhere dense sets. The cover in `Category.Covered` consists of an internal sequence of prefix lengths and a sequence of actual quotient events on those prefixes. Each `Cylinder` is Borel by pullback and meager there. Every tuple in U must have a restriction in one of the listed events.
* `Category.TailErgodic` at h quantifies over each i at least h. On the original factor every invariant Borel set or its complement must be meager. The first conclusion is the equivalence between AllCovered and existence of such an h.
* For **every** such h and **every** internal U on Q whose lift has the Baire property, one obtains a Borel quotient subset H of that head. `Category.Measurable` means an open approximation with meager symmetric difference. `Category.Agrees` covers every tuple where U differs from membership of its restriction in H by one countable union of negligible cylinders.

## Lines 1526–1542 — Probability

* Quantification over μ is inside the probability conclusion. `Probability.Supplied` requires a graph over the model's omega of arbitrary Borel probability laws on the input factors. Each `Law` has exactly the indicated Borel domain, number-cut values, zero at the empty set, value one on the whole space and countable additivity on disjoint internal sequences. No fairness, invariance, quasi-invariance or common distribution is assumed.
* The conclusion gives **existence and uniqueness** of a graph ν satisfying `ProductLaw M X Dm μ M.omega ν`. This is an actual Borel probability on the full original chart with the product values for every finite rectangle. For **every** such ν the theorem gives `ProbabilityDetection`. Its first clause is `NullDetection` iff there exists an h with `EventuallyErgodic`. Each `RowErgodic` requires that an invariant Borel set or its complement has value zero under its own row law.
* `CompletedEvent` at value r means a Borel representative of value r and agreement outside a Borel null set. A zero value is represented by the empty cut. `NullDetection` requires every quotient subset with completed-null pullback to have `QuotientCovers`. An internal `QuotientRoster` lists actual quotient cylinders. Every point must be in some listed member. `QuotientSmall` identifies a member pointwise with a prefix event by restriction and requires its Borel pullback to be null. The imported `quotient_small_prefix` proves equivalence with nullity under every product graph of that prefix. Existence for the prefix follows from `product_law`.
* For every qualifying h, every internal quotient subset Z, and every r for which its pullback is a completed event of value r, `QuotientHead` supplies a Borel quotient head and a roster of null cylinders. At every tuple outside every member of the roster, Z agrees with its head pullback. The category tail and each probability tail are quantified independently.

## Lines 1545–1633 — Printed proof dependencies

| Lines | Category projection | Probability projection |
|---|---|---|
| 1545–1552 | `sectionAt_ku`, `prefix_ku`, `block_ku`, `Valid.finite_ergodic`, `Ergodic.saturate` | `fixed_law_fubini`, Borel section levels, `finite_ergodic`, `saturation_conull` |
| 1554–1588 | `good_step`, `failed_cylinder`, `failed_tail`, `continue_prefix` | `probability_continuation`, `realize_good` and the conditional failure estimates |
| 1590–1607 | `witness`, `opposite`, `two_sided`, `category_positive` | `inner_borel`, `recover`, `head_completed`, `probability_head`, `probability_detection_forward` |
| 1609–1621 | Independent measure argument | `choose_options`, `select_trials`, `tilt_law`, `finite_equivalence`, `old_null`, `borel_cantelli`, `singular_products`, `probability_detection_reverse` |
| 1623–1633 | `unbounded`, `fresh`, `Restriction.comeager`, `Restriction.obstruction`, `category_negative` | Real-code choices used in the probability construction above |

The original category endpoint is at `2248e4bce3e6df5bbedc51d24fe503834fb54e9f`, Git blob `a1b0e0b2fbd536f1dad91955e843a10081dac611`. The probability endpoint is at `685d0245500dacdfbfb50ed68fc0e5c060aa93d7`, Git blob `9d2aa2b4424ccd3f6913b8d1fc34badfc1c982f0`. The joint proof applies `Category.category_finite_detection ad p` and specializes `Probability.probability_finite_detection_8_10_1 M ad` at X, Dm, C, R, E and the identical p. No new choice or transport lemma is involved.

## Separate ordinary reading

The ordinary ZFC joint theorem `FD.printed_finite_detection_8_10_1` is at `481a0a26db6ba4936b44e6fc4852af67c6fc5049`, `invariants-and-universality/lean/preserved-codex/8101-ordinary-finite-detection/src/Printed8101.lean`, line 18, Git blob `0dd47de1beab1557f7d6f4cce81f6c6a9b67e693`. Its source was checked by identity and inspected as a cross-reference only. It is absent from the joint imports.
