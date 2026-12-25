# Theorem 9.4.1 · Marked-roster classification

The endpoint is `InvariantsUniversality.MarkedFreeze.printed_9_4_1` in
[src/IU941.lean](src/IU941.lean). Its five conjuncts follow the order of the
[printed theorem](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/marked-roster.tex#L14-L23).
The text enters Chapter 9 through `Source/InvariantChoice.tex`, line 2137.
All line references below refer to `Source/marked-roster.tex` at that commit.

## Scope and notation

| Printed expression | Lean representation |
| --- | --- |
| Lines 3–12, every proper Borel ideal on ω containing Fin | `I : BorelNatIdeal` has finite-set inclusion, downward closure, binary unions, properness and the Borel test on Cantor codes. `Solecki.PIdeal` is the countable upper-bound condition modulo finite sets. |
| C, Y and the displayed Y^ω | `JPCube.Cantor` is ℕ → Bool. `MarkedRoster.Row` consists of injections ℕ → Cantor. `Base` is ℕ → Row with the inherited product topology. |
| R, M_I and T | On injections, equal ranges and equal tails mean exactly a finite permutation. `IdealHead I` requires `sameBase` and small `headDifferences`. `HeadT` is the finite-difference case by `headT_finite`. Every T in the combined statement uses the displayed heads. `head_marked_bireduction` and `headPower_markedPower` transfer the public actual-mark results. |
| Borel comparison | `BorelRed R S` requires a measurable map preserving and reflecting the relation for all input pairs. Bireducibility uses both directions. Strictness uses the forward reduction and the negation of the reverse. |

## Claim by claim

**(i), line 17, proof at line 49.** `Compact941.classification_clause_i`
quantifies over every ideal, then every nonempty open V. A candidate is an
actual nonempty compact subset of V in the relative Vietoris hyperspace.
`cofinalFamily` requires a Borel reduction from the full space into each
member and containment of some member in each comeager Borel test. Inclusion
gives the reverse reduction. The analytic family is the continuous image
of the open set of parameters whose product templates fit inside V.
`Retains` quantifies over all nonmeager Borel restrictions in the given
presentation. For each nonempty countable index set K and each family of
ideals J, `joined` tests each block and `unflatten` gives a homeomorphism
preserving and reflecting the product comparison. This includes finite
nonempty families. The empty product has one class and does not have the
degree of an M_I. In the final product one arbitrary factor is given in
its witnessing Polish presentation, with only its retention property used.

**(ii), line 18, proof at line 108.** The endpoint uses the interval-duplication
reduction `headT_to_idealHead` and `idealHead_t_and_no_epi_nonmeagre` from
`IUMarkedFreezeClassificationClauseIIStock`. It displays both the global
obstruction to `EPiToken.epi` on the genuine `EPiDomain Cantor` and the
obstruction on every nonmeager Borel A in Base. The restriction map has
domain A, with no invariance assumed for A.

**(iii), line 19, proof at lines 113–171.** `printed_9_4_1_iii` uses
`PolishOrbitReducible` for the existence of a reduction to the orbits of
a Borel action of a Polish group on a standard Borel target. The positive
branch uses the existing `CLI M` metric, its completeness, Polish group
structure, left invariance and continuous action on Base. The Π⁰₃ bound is
on the displayed graph, with `IsPi03` a countable intersection of countable
unions of closed sets. `Solecki.idealHead_not_polish_orbit_of_not_pIdeal`
excludes every non-P case. For the last sentence the endpoint quantifies over
all complete, second-countable metric groups with a basis of open subgroups
and bi-invariant distance, and all standard Borel targets with measurable
action. The open normal sequence gives the countable quotient charts for
`pi03_source_orbit_reducing_to_quotient_chart_reduces_epi`.
The public equivariant embedding into a continuous action handles Borel
actions before applying that result. Part (ii) then excludes the reduction.

**(iv), line 20, proof at lines 173 and 188.** `markedModelClassifiable`
uses an arbitrary countable relational signature and isomorphism on
models with domain ℕ. `markedPCPStar` asks for bireducibility to a Borel
restriction of a product, with countability of every raw coordinate
projection of every class, exactly `MarkedRank.IsPCPStar`. To implement the
cited upper bound, `pcpStar_to_jOne` uses first reflection and invariant
separation to obtain countable lists inside coordinate classes, then
Lusin–Novikov enumeration and tagged countable ranges. It assumes no
enumerator of the raw projection. `printed_pcpStar_threshold` combines the
model threshold with the public one-block and countable-block presentations.
`IsFinIdeal`, `IsFinPlusFullIdeal` and `IsJThreeIdeal` encode Fin, finite
restriction to the first summand of an ℕ ⊕ ℕ bijection and finite vertical
sections for an ℕ × ℕ bijection. The degree assertions use both directions
of the public bireductions. `marked_finite_powers` flattens Fin n × ℕ for
each n > 0. The diagonal and `marked_power_not_eOneThree` give strictness
at ω in `marked_countable_power_strict`.

**(v), line 21, proof at lines 188–190.** `marked_product_boundary` gives
the strict-comparison iff, both nonreductions for every other P-ideal,
and the reverse reduction for each non-P-ideal. `EOneThree` is eventual
equality of Cantor sequences times rowwise eventual equality of bit sequences.
The cited weak dichotomy is used only in its P-ideal lower-cone instance.
The helper `types_of_product_reduction` discharges that instance with the
published specialized lemmas `nonstandard_exhausted_ideal_has_nonexhausting_singleton_tail`,
`tailRoster_exact`, `tall_tail_closed_bank_generic` and
`tall_tail_classes_meagre`. The increasing closed tests are agreement after
a cutoff, applied once to the real sequence and once per bit row.
The J₃ case then uses the printed power obstruction. The non-P case
uses `Solecki.eOneThree_idealHead_of_not_pIdeal` directly. This proof
neither assumes nor claims the full general weak dichotomy.

## Existing Lemma 9.4.4

Lines 97–106, label `mr:fresh`, already have the exact endpoint
[`FreshMarked.marked_head_not_epi_on_nonmeagre`](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/lean/marked/MarkedFinal.lean#L2761-L2780).
It quantifies over every measurable nonmeager D in Base and rules out each
measurable preserving-and-reflecting map from D into the actual EΠ domain.
It is imported through the existing public proof chain. No new proof or
separate replay of that lemma is included.
