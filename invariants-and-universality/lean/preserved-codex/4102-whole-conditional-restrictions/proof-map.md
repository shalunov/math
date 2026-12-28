# Printed proof crosswalk

The reference is shalunov/math, invariants-and-universality/Source/transfinite.tex,
Git blob fc454b516fbc30a9249f198e884834b05e649cd6. The public target module
IU4102.lean, Git blob 13e16c082b20a44f16637b912acc52eb50ab4d5c, is unchanged.

| Printed lines | Formal content |
| --- | --- |
| 2135–2143 and 2241–2243 | IU4102Physical.classRecoding and pairRecoding in IU4102BandRecoding.lean provide simultaneous canonization on the fixed original raw carrier for an arbitrary ordinal list. The Borel requirement is on the raw recoder. The observers themselves are arbitrary. |
| 2195–2216 | IU4102.lean defines rules, legal, meet, sup, tail, adm and cost. The quantifiers in legal give an injection separately for each class. The index ordinal alone orders the list. IU4102.Native.zeroAdmissible in IU4102Cost.lean uses nonemptiness of each target. The tail is the ordinal order type of the indicated difference. |
| 2218–2228 | IU4102.conditionalRestrictions in IU4102ConditionalRestrictions.lean has the full type statement V including ladder and tower existence, arbitrary target ladders and towers and the final universal equivalence in bounds. |
| 2231–2239 | IU4101Chart.original_geometry, quotientIdentification and IU4102.Native.simultaneousIntervals use one presentation. IU4103Interval.lean gives intervalUpper. IU4102Bounds.lean gives attainedEither from genuine Attained geometry, covering non-forward intervals by the singleton row. The tower definition at height zero has exactly the empty set as its unique element. |
| 2241–2244 | The diagram pairCriterion consumes pairRecoding. IU4102CommonDescent.lean constructs commonDescent for the class maps of arbitrary legal kernels, obtaining a single CutPullback. pullbackMeet handles intersections at their literal suprema, including the empty family. |
| 2244–2249 | IU4102ClassTransfer.lean proves restrictedQuotientEmb, classImage, classCarries and classIntervalCarries. admissibleFromPullback uses a maximizing interval for each rule independently. PreservesClasses.allTails and simultaneousIntervals give the simultaneous claim, using the same map and cuts throughout. |
| 2251–2256 | IU4102Cost.lean proves leastFixedCost and fixedCostExists. IU4103Upper.lean proves fixedVectorUpperOfGeometry. IU4102Bounds.lean proves boundsFromActualGeometry, with the universal lower bound, minimizing family, upper bound for every class and both directions for every Y. |

## The shared recoding proof

The public physical-band-matching directory and original V12 artifacts supply
the starting constructions. The full composition is in the flat source graph.

1. IU4102GuardedHidden.lean supplies the original carrier map and guard tests.
   It uses the fixed bottom data and preserves and reflects every prefix.
2. IU4102InitialPair.lean constructs initialPair. It saturates both matches,
   computes one cutoff, freezes their early rungs, and tests that enlarged
   incidence before extending. IU4102LateCross.lean proves exact agreement of
   late lower slots under the physical actions. IU4102LongCompatible.lean
   combines old and new entries. IU4102MeldShape.lean, IU4102LongStage.lean
   and IU4102ContinuingReady.lean merge and realize both continuing words.
3. IU4102AllInsertions.lean treats lower, split, first successor, second
   successor and higher ranks. IU4102MixedTable.lean handles shared
   requests. The middle and extra rows handle old and new classes, retaining
   the continuing tail observations.
4. IU4102SplitService.lean combines these finite constructions at a common
   horizon, using the actual private-side witness. Its separate and classes
   theorems use finite orbit fusion to obtain the negative direction,
   while preserving the original positive agreement. All members use the
   same recoder and quotient injection. IU4102BandRecoding.lean discharges
   these remaining finite obligations.
5. The exact receiver in this linked graph is printedFromPairRecoding in
   IU4102PublishedBounds.lean. The requested name printedFromBandRecoding
   does not occur in the supplied V12 or refreshed public source. The final
   proof applies the checked receiver to the constructed pairRecoding and
   checks the result directly against the unchanged public statement.
