# §18.7.3 · Common answers with homogeneous pairs

Target [`end:model`, lines 865–878 and 881–891](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/return.tex#L865-L891). The book's TeX blob is `22d09b797af6280f104a8426d1e935289b945bf0`. This crosswalk covers the **generic equivalence** and its one-sided sufficiency. The separate application to theories T on lines 879–881 is proved in [the model module](src/IUEndModel1873Models.lean). The upper bound for a theory's isomorphism relation remains the printed hypothesis.

## Statement correspondence

All new declarations live in `InvariantsUniversality.EndModel`. See the elaborated type and expanded predicates in [AuditConclusion.log](evidence/generic/AuditConclusion.log). The two endpoints share the same four conclusions and the same ordered-pair conclusion.

* [`original1873_common_answers_homogeneous_pairs_iff`](src/IUEndModel1873OriginalHomogeneousFixedAnswersBiconditional.lean) is the supplied generic endpoint, with the public `JointArrowNativeTests` bundle. In this bundle a `LocalExperiment` includes its controlled local production theorem. It also permits an arbitrary family of marked tests.
* [`printed1873_common_answers_homogeneous_pairs_iff`](src/IUEndModel1873PrintedTests.lean) specializes the quantifier to printed physical experiments and countably many marked tests. It proves both directions for this scope. `Printed1873Tests.native` obtains each local solver using [`PrintedUniformExperiment.toLocal`](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/lean/verified/followup/PrintedJointOptimalLaws.lean#L733-L761), so the data presented to this theorem contain no such solver. The graph of F is Borel by pullback along F ≤ᴮ J₁, proved in this wrapper.

| Printed hypothesis | Lean representation |
|---|---|
| 0 < a < ω₁ | `a : Ordinal`, `Countable (Iio a)`, `0 < a`. The public `instantiatedPrintedIntervalTheorem` supplies the address ladder at a, and at 1 by countable descent. |
| E ∼ᴮ Jₐ | `hE` gives both measurable reductions as actual maps reflecting and preserving the setoid relation. The underlying X is standard Borel. The reduction into Jₐ supplies graph measurability when used in necessity. |
| F ≤ᴮ J₁, at least two classes | The setoid on a standard Borel Y has `below` and a pair witnessing `¬ F.r x y`. The printed jump at 1 and the injective list version are related by separately checked reductions in both directions. |
| Countable observations and §1 constraints | In the printed endpoint J is nonempty and countable. Each rule uses arbitrary S and T and an analytic equivalence relation H on a nonempty standard Borel target, exactly as in the [conditional rules](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/prologue.tex#L100-L124). The more general supplied theorem needs only reflexivity of the target relations. The predicate `Chapter1.satisfiesKernelRules` permits separate reductions for every conditioning class. `CutAdmissible` uses actual interval-code reductions. `Chapter1.cut j univ` is j(N). |
| Any permitted coarsening system | The universal quantifier takes every `K : J → Setoid X` with analytic graph, pointwise coarsening of E and the prescribed rules. Public `AnalyticBorelGraph` means `AnalyticSet` in a compatible Polish topology. Graph Borelness is needed only for the particular witness bank in the whole-cut obstruction. |
| Four families, then ordered tests | Choose K, the entire test bundle, then any countable O and any family of standard Borel value spaces. Each read is measurable on `PairApart E`, the subtype of E-inequivalent ordered pairs, with separate invariance in both coordinates. There is no symmetry or finite-palette restriction. |
| A single F-copy | There is one center and one measurable `g : Y → X`, with `F.r a b ↔ E.r (g a) (g b)`. The same g occurs in the four conclusions and in every read via `hostPairMap`. Fixed answers may depend on the test but must work at all points of this copy. |
| Pinning | The statement uses the public `PrintedFirstJumpLiteralPosetPinned F` which quantifies over ordinary nonempty forcing preorders and Borel codings. The accepted equivalence with ground pinning supplies the exact conversion used by the host theorems. |

## Fixed answers

[The four requirements, lines 3–36](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/return.tex#L3-L36) are encoded together in [`Original1873FourAnswersOn`](src/IUEndModel1873ActualOrderedSufficiencyAllFour.lean). The common center fixes the K-class at every index, an allowed native requirement in the first clause. Test families use countable total index sets mapping into the observed set, thus allowing repeated tests at an observation and zero tests there.

1. `Problem.Local` tests every reduction of `endMenuLiftedFS B.L 1` into a single control class, using class-specific standard Borel answer spaces. `ULift` changes only the universe. The answer for each test is a single element of every required good set on the copy.
2. Each printed experiment has the prescribed jointly measurable invariant reward and the physical hypotheses of its case. The three constructors cover a first marginal with band, two marginals with the repair condition, and Haar difference. The controlling finite measure may vary by class. The answer belongs to Q and realizes the supremum of the scores on every parameter of the copy.
3. `EndExactCompactField` supplies the compact answer space at the quotient class, classwise analyticity, upper semicontinuity, mixing and all finite price tests. One point of the center's space satisfies every quota at every point of the copy.
4. Each joint Borel event is constant on the indicated K-classes. The conclusion includes equality of the events and `EndExactSameMarkedPresentation`. The measurable equivalence acts identically on records and preserves all the specified finitary operations and masks.

## Proof correspondence

| Printed lines | Checked step |
|---|---|
| 884–885 | [Sufficiency](src/IUEndModel1873ActualOrderedSufficiencyAllFour.lean) turns j(N) < a into j(N) + 1 ≤ a. Public `endExact_printed_passing_all_four` supplies all answers on one diagram copy. The public initial-degree reduction places J₁ in that very diagram. Only Jₐ ≤ᴮ E is used. |
| 885–886 | [Ordered refinement](src/IUEndModel1873ActualJOneOrderedRefinement.lean) pulls every read back to that J₁-copy and applies `host_up_ordered`. All coordinates use the same refinement. The final map is the composition with the initial reduction. `original1873_four_answers_precompose` records persistence under precomposition. |
| 886–888 | [Classification](src/IUEndModel1873ActualLabelledCountableProductAndFSClassification.lean) tags each diagram by its index, so matching in the jump recovers that index. Ordinal induction handles zero, successor and labelled limits. [Pinning](src/IUEndModel1873ActualCanonicalHostForcesPinning.lean) pulls the classification back by E ≤ᴮ Jₐ. Universal kernels and no solution tasks isolate the ordered tests. Public hull enlargement and the single host coloring give literal pinning. |
| 888–890 | [Whole-cut singleton obstruction](src/IUEndModel1873ActualWholeCutSingletonObstruction.lean) uses the actual Borel witness bank at zero residual cut. Singletons label classes by an injection on chosen representatives. Each such problem is locally solvable for the stipulated relation. A fixed label at every index puts any image in one joint class. Its reduction to the trivial residual code forces one E-class. The terminal proofs use the two distinct F-classes to contradict this. |

The public [`JointArrowNativeTests` declaration](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/lean/verified/post-halfway/IUEndJointArrowNativeEquivalence1871.lean#L17-L44) is used as a data type. The ordered step uses the actual ordered host result. No finite coloring equivalence is substituted for the conclusion here.
