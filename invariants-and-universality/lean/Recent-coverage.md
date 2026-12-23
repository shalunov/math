# Partial formalization: new checked results

The statement references below use the [425-page published manuscript](https://github.com/shalunov/math/blob/f6cbb349edc8933d1fdfaced691c73d3a0e0aa69/invariants-and-universality/Invariants-and-Universality.pdf). The theorem labels and statements in this batch are unchanged from the source revision used for formalization. This is partial coverage, not a proof of every result in a listed section. Each row uses stock Lean 4.35.0 and pinned Mathlib with no nonstandard axioms. This is local Lean verification, not a hosted Palomar verdict.

| Printed claims | Lean modules | Scope |
| --- | --- | --- |
| 1.2.1, 1.5.1–1.5.3 | [IUOrdinalConditionalSpine](ordinal/IUOrdinalConditionalSpine.lean) | Class restriction and the three ordinal enlargement and extremality criteria |
| 1.6.1 | [CommonSolutions](ordinal/CommonSolutions.lean) | Common solutions versus joint fibers, including the Borel incidence clause |
| 4.6.7 | [CompactRectangles](marked/CompactRectangles.lean) | Compact rectangular retention from the local families |
| 7.3.2 | [AnalyticQuotaStandard](transport/AnalyticQuotaStandard.lean) | The necessary and sufficient finite tests for an invariant Borel choice |
| 11.1.1–11.1.4 | [Concentration](measure/Concentration.lean), [FiniteSimplex](measure/FiniteSimplex.lean), [GeneratingObservations](measure/GeneratingObservations.lean), [RecoverableLabels](measure/RecoverableLabels.lean) | Arbitrary measurable bases; concentration, finite simplex and exact recovery by labels |
| 13.2.2 | [IntervalIdentification](transport/IntervalIdentification.lean) | Actual joint extension and independent in-interval selection iff all finite disjoint rational tests pass |
| 17.4.5 | [WeakSpectrumExact](sparse/WeakSpectrumExact.lean) | All three covering-budget equivalences at each fixed subdivision length |
| 17.6.2–17.6.4 | [RadiusTestExact](sparse/RadiusTestExact.lean), [DegreeThresholdExact](sparse/DegreeThresholdExact.lean), [DegreeThresholdRemoval](sparse/DegreeThresholdRemoval.lean) | Exact graph test classes, degree threshold and threshold removal at the printed scope |

The conditional results towards Theorems 1.3.1 and 1.4.1 and the joint-fiber equivalence in Theorem 13.1.2 are not claimed as complete proofs of those three numbered statements.

Run `bash replay.sh ordinal`, `bash replay.sh marked`, `bash replay.sh measure`, `bash replay.sh transport`, or `bash replay.sh sparse` from this directory. The source uses the committed toolchain and Lake lock.
