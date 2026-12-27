# Partial formalization: new checked results

Edition X has checked Lean proofs for **411 of 425** numbered results. This includes 410 of the original 424 and the new Theorem A.1.3. The original formalization assignments and build are unchanged.

The statement references below use the [published manuscript](https://github.com/shalunov/math/blob/main/invariants-and-universality/Invariants-and-Universality.pdf). The theorem labels and statements in this batch are unchanged from the source revision used for formalization. This is partial coverage, not a proof of every result in a listed section. Each row uses stock Lean 4.35.0 and pinned Mathlib with no nonstandard axioms. This is local Lean verification, not a hosted Palomar verdict.

| Printed claims | Lean modules | Scope |
| --- | --- | --- |
| 2.2.4 | [Matching with compact target symmetries](preserved-codex/224-whole-compact-target-matching/IU224Printed.lean#L38), [verification](preserved-codex/224-whole-compact-target-matching/evidence/kernel.log) | Under internal AD, the target orbit law is a Rudin–Keisler image of the ordered tensor with arbitrary outer ultrafilter exactly when the finite-to-one matching satisfies the directed Turing bounds and equivariance under the complement fixer, and the remaining orbit law is an image of the outer ultrafilter. Both directions apply to finite or countably infinite lists. |
| 2.2.3 | [Common lower degrees](preserved-codex/223-whole-common-lower-degrees/whole223/src/IU223Printed.lean#L15), [explicit law](preserved-codex/223-whole-common-lower-degrees/whole223/src/IU223Printed.lean#L28), [verification](preserved-codex/223-whole-common-lower-degrees/whole223/receipts/IU223Printed.kernel) | Under internal AD, one full event tests every nonempty finite intersection of singleton supports by common lower degrees outside the positive-cone sets. The joint law determines the intersections. Pair independence is equivalent to disjoint support, and pairwise independence implies joint independence on all internal quotient events, with arbitrary representative lifts. |
| 2.2.5 | [Products of finite unordered powers](preserved-codex/225-whole-unordered-powers/src/IU225Printed.lean#L94), [verification](preserved-codex/225-whole-unordered-powers/receipt/IU225Printed.kernel) | For arbitrary internally countable rosters of positive finite unordered blocks under AD, the target is a Rudin–Keisler image exactly when each source block is discarded or assigned with the required directed Turing inequality and contributes one or its full size. Every target total is exact. Both original versions, including empty rosters, are checked. |
| 8.7.3 | [Equality after one jump](preserved-codex/873-whole-equality-after-one-jump/src/IU873Equality.lean#L78) | For the actual internal translated image law under AD, the original essential set is nonempty finite, and on one full product-law event the base-and-input joint degree is below the output, the output is below its jump, and the jumps coincide. The same-model support premise is discharged by the checked §8.8.1 exclusion. |
| 8.7.2 | [Matching with an arbitrary outer law](preserved-codex/872-whole-arbitrary-outer-law/src/IU872Printed.lean#L18), [verification](preserved-codex/872-whole-arbitrary-outer-law/README.md) | In arbitrary internal ZF+AD, both directions of the printed ordered-tensor Rudin–Keisler matching hold for any outer ultrafilter and finite or countable arrays. Every realizing map has finite disjoint essential input sets that its outputs compute; the residual outputs have the actual joint outer-law image. |
| 2.2.2 | [Unordered support decomposition](preserved-codex/222-whole-unordered-support/grid/src/IU222Printed.lean#L20), [verification](preserved-codex/222-whole-unordered-support/README.md) | In an arbitrary internal model of AD, each internally countable family of finite-valued degree maps has one common full-measure event on which every output splits into blocks of fixed positive sizes, indexed by fixed finite heads. A degree is in a block exactly when its Turing-cone incidences are that head. Also proves the independent redraw criterion for singleton outputs and discharges the finite-slice input. |
| 1.2.1, 1.5.1–1.5.3 | [IUOrdinalConditionalSpine](ordinal/IUOrdinalConditionalSpine.lean) | Class restriction and the three ordinal enlargement and extremality criteria |
| 13.B.3 | [The parameters survive](preserved-codex/13b3-parameters-survive/src/IUActualSurvivalEndpoint.lean#L125), [semantic form](preserved-codex/13b3-parameters-survive/src/IUActualSurvivalSemantic.lean#L75), [verification](preserved-codex/13b3-parameters-survive/README.md) | Over an arbitrary transitive-set ground with the ordinary set-theory fragment, every set having a sharp is preserved by every internal set forcing and actual generic filter. The true relative hierarchies and all internal ordinal-length good-indiscernible and well-founded remarkable diagram realizations are retained. |
| 17.9.6 | [Fixed-cardinal independence](preserved-codex/1796-whole-fixed-cardinal-independence/src/Shkarin1796.lean#L18), [verification](preserved-codex/1796-whole-fixed-cardinal-independence/README.md) | At the same internal $\aleph_{\omega_1}$, a GCH ground and a Cohen extension decide the four group/variety universality assertions and all the real Clarkson Banach assertions for $p>2$ in opposite directions. In the extension the minimum covering-list sizes are $2^\kappa$. Both relative consistency halves use the book formalization's set-sized ZFC model convention. At $p=2$, the ordinary isometric Hilbert-space host works at every infinite density bound. |
| 8.2.4 | [Coded Borel version](preserved-codex/824-whole-coded-borel/src/CodedBorel824.lean#L23), [verification](preserved-codex/824-whole-coded-borel/README.md) | In arbitrary internal ZF, eventual membership in a coded Borel family of Turing ideals gives the diagonal cone conclusion. Coded Borel real functions preserving Turing cones are likewise above the identity on a cone. No choice, determinacy, or invariance premise in the ambient model. |
| 8.9.1 | [Ordered matching](preserved-codex/891-whole-ordered-matching/src/IU891OrderedMatching.lean#L11), [verification](preserved-codex/891-whole-ordered-matching/README.md) | Under original internal AD, reduction between arbitrary normalized words holds exactly for distinct random-site assignments with the prescribed Turing comparison, category-block assignments, and preservation of strict opposite-type order. The same-model failure-code premise is discharged. |
| 8.6.2 | [One-sided absorption](preserved-codex/862-whole-one-sided-absorption/src/IU862OneSidedAbsorption.lean#L18), [verification](preserved-codex/862-whole-one-sided-absorption/README.md) | Under internal AD, proves both directions of one-sided absorption, right-factor strictness on any carrier, strictness of the independent product of strict witnesses, and all equivalences for translated Lebesgue laws. |
| 8.8.1 | [Martin measure as an outer factor](preserved-codex/881-whole-martin-outer/seal/src/IU881MartinOuter.lean#L52), [verification](preserved-codex/881-whole-martin-outer/README.md) | For all finite and countable lists under internal AD, the Martin-outer factor cancels in both directions of Rudin–Keisler comparison, and every internal intermediate ultrafilter on the original degree set equals Martin measure. |
| 17.9.5 | [One guest omitted by the whole list](preserved-codex/1795-whole-one-guest/IU1795abelian/src/ForcedAbelianGuest1795.lean#L54), [verification](preserved-codex/1795-whole-one-guest/README.md) | Full Boolean forcing statement in both Cohen cases and the guarded general extension. Actual complete Boolean and every prime-exponent elementary abelian guest, and real Banach guest with the Clarkson bound for every real p > 2, avoid topological embeddings into every host on the short list. |
| 13.B.4 | [All-set sharps in the smaller concrete upper cardinal](preserved-codex/13b4-whole-all-set-sharp/src/IUActualAllSetSharp.lean#L403), [verification](preserved-codex/13b4-whole-all-set-sharp/README.md) | For inaccessible κ with the printed good sequence for every predicate on κ, the actual membership structure on Vκ satisfies that every set has a sharp. The witness-independent checks use true relative constructible levels, full signed diagrams and all internal ordinal lengths. |
| 11.12.2 | [Preservation of agreement](preserved-codex/11122-whole-preservation-of-agreement/extend/src/IU11122PreservationOfAgreement.lean#L37), [verification](preserved-codex/11122-whole-preservation-of-agreement/README.md) | In the actual fair-product random extension on any index set injecting into a ground universally null set, continuous agreement on a positive-outer-measure subset persists for every total real function. The main lemma has no nonempty-index or countability premise. |
| 1.6.1 | [CommonSolutions](ordinal/CommonSolutions.lean) | Common solutions versus joint fibers, including the Borel incidence clause |
| 4.6.7 | [CompactRectangles](marked/CompactRectangles.lean) | Compact rectangular retention from the local families |
| 7.3.2 | [AnalyticQuotaStandard](transport/AnalyticQuotaStandard.lean) | The necessary and sufficient finite tests for an invariant Borel choice |
| 11.1.1–11.1.4 | [Concentration](measure/Concentration.lean), [FiniteSimplex](measure/FiniteSimplex.lean), [GeneratingObservations](measure/GeneratingObservations.lean), [RecoverableLabels](measure/RecoverableLabels.lean) | Arbitrary measurable bases; concentration, finite simplex and exact recovery by labels |
| 13.2.2 | [IntervalIdentification](transport/IntervalIdentification.lean) | Actual joint extension and independent in-interval selection iff all finite disjoint rational tests pass |
| 17.4.5 | [WeakSpectrumExact](sparse/WeakSpectrumExact.lean) | All three covering-budget equivalences at each fixed subdivision length |
| 17.6.2–17.6.4 | [RadiusTestExact](sparse/RadiusTestExact.lean), [DegreeThresholdExact](sparse/DegreeThresholdExact.lean), [DegreeThresholdRemoval](sparse/DegreeThresholdRemoval.lean) | Exact graph test classes, degree threshold and threshold removal at the printed scope |

The conditional result toward Theorem 1.3.1 and the joint-fiber equivalence in Theorem 13.1.2 are not claimed as complete proofs of those two statements. The complete proof of 1.4.1 is listed below.

See the replay commands below for the committed toolchain and Lake lock.

## Additional complete numbered results

The source proofs below use the same Lean 4.35.0 and Mathlib locks. Paths in this table are relative to this Lean directory. Several files carry shared proof infrastructure; auxiliary Lean declarations are not counted as separate numbered results.

| Book result | Scope | Endpoint source |
| --- | --- | --- |
| 1.4.1 | Simultaneous attainment | [Ordinal proof](ordinal/IUPrintedSimultaneousAttainment.lean) |
| 4.2.2 | Raw interval degrees and the literal spaced schedule | [Instantiated interval theorem](ordinal/IUInstantiatedPrintedIntervalTheorem.lean) |
| 4.6.6 | Compact product | [Compact product](marked/CompactProduct.lean) |
| 9.4.2 | Compact cofinal row tests | [Marked row endpoint](marked/MarkedCofinal.lean) |
| 11.2.1 | Disjoint observation capacity and weak/setwise compactness | [Disjoint observations](measure/DisjointObservations.lean) |
| 11.2.2 | Optimal domination, exact radius and centers | [Optimal domination](measure/OptimalDomination.lean) |
| 11.2.3 | Algebraic ideals | [Algebraic ideals](measure/AlgebraicIdeals.lean) |
| 11.2.4 | Same-rank packing | [Packing endpoint](measure/PackingFromSameRanks.lean) |
| 14.4.3 | Atomless product forward randomizer, values and attainment | [Product sources](transport-endpoints/one-target/ProductMonge.lean) |
| 17.1.1 | Exact singular valencies at aleph-omega | [Main singular-valency theorem](sparse/MainSingularValencyExact.lean) |
| 17.2.1 | [Root calculation](sparse/PairedRootSolution.lean#L9-L20) | The exact rooted product cofinality and both unrooted losses for connected radius-two guests, with every positive uniform subdivision and lower bounds against arbitrary hosts of the original size bound. [Verification](sparse/PairedRoot-17.2.1-17.2.2-verification.md) |
| 17.2.2 | [Valency diagonal](sparse/Solution.lean#L10-L19) | Cofinal failure gives the strict product bound. At every singular cardinal, one valency-preserving host forces eventual ordinary single-host universality. The proof also gives the root-loss bound for each covering budget. [Verification](sparse/PairedRoot-17.2.1-17.2.2-verification.md) |
| 17.2.3 | Bipartite product lower bound | [Bipartite product](sparse/BipartiteProductExact.lean) |
| 17.3.1 | Global valency bounds and exact cases at singular cardinals | [Global singular valency](sparse/SingularValencyGlobalExact.lean) |
| 17.3.4 | Local degree capping | [Local capping](sparse/LocalDegreeCappingExact.lean) |
| 17.3.5 | Eventual SCH | [Eventual SCH](sparse/EventualSCHExact.lean) |
| 17.3.6 | Attained minimum over tail cardinal products | [Cardinal products](sparse/CardinalProductExact.lean) |
| 17.4.1 | Weak forest and countable-block unfolding | [Block unfolding](sparse/BlockUnfoldingExact.lean) |
| 17.4.2 | Exact graph and forest joint universality numbers from tail menu cofinalities, including arbitrary graph hosts and the one-host criteria | [Branch-menu theorem](sparse/Ch17ExactMenuTheorem.lean) |
| 17.4.3 | Exact forest joint number at ℵω and one valency-preserving isometric host for the componentwise bounded-block class at every non-fixed-point singular strong limit | [Bounded-component theorem](sparse/Ch17BoundedComponentsExact.lean) |
| 17.4.4 | Exact whole-neighborhood covering budget at every finite-successor limit, for graphs and forests; arbitrary-host lower bound and one-host criterion | [Whole-star theorem](sparse/Ch17WholeStarsExact.lean) |
| 17.6.1 | Singular aleph fixed points and radius-two tree tests | [Fixed-point valencies](sparse/FixedPointValencyExact.lean) |
| 17.9.1 | Simultaneous preservation of original left metrics and identities | [Group universality](group/GroupUniversality.lean) |
| 17.9.2 | Smaller-character group universality | [Group universality](group/GroupUniversality.lean) |

For a source replay, run ./replay.sh with one of ordinal, marked, measure, sparse, group or product-monge. The product lane builds the unchanged one-target conditional-reading source before ProductMonge; the group lane shares one completion and elementary-model development between both endpoints. This is partial book coverage, not a claim of whole-book formalization or hosted registry verification.

## Measure geometry and statistical experiments

Run `bash replay.sh measure` to check these additional numbered results with the pinned toolchain.

| Book result | Endpoint source |
| --- | --- |
| 11.3.1 | [MetricDecoding](measure/MetricDecoding.lean) |
| 11.3.2 | [SecondMarginal](measure/SecondMarginal.lean) |
| 11.3.3 | [AffineProductRefinement](measure/AffineProductRefinement.lean) |
| 11.3.4 | [RigidReconstruction](measure/RigidReconstruction.lean) |
| 11.3.5 | [FiniteRankClassification](measure/FiniteRankClassification.lean) |
| 11.5.1 | [BestApproximations](measure/BestApproximations.lean) |
| 11.5.2 | [EqualWeightsRounding](measure/EqualWeightsRounding.lean) + [EqualWeightsAttainment](measure/EqualWeightsAttainment.lean) |
| 11.6.1 | [PurificationSequences](measure/PurificationSequences.lean) |
| 11.6.2 | [AdditionalMomentConstraints](measure/AdditionalMomentConstraints.lean) |
| 11.7.1 | [OrdinaryJoin](measure/OrdinaryJoin.lean) |
| 11.8.1 | [MinimaxRecovery](measure/MinimaxRecovery.lean) |
| 11.8.2 | [LiftFamilyWeights](measure/LiftFamilyWeights.lean) |
| 12.1.1 | [PrintedThresholdUpperChannel](measure/PrintedThresholdUpperChannel.lean) |
| 12.1.2 | [PrintedInformationInterval](measure/PrintedInformationInterval.lean) |
| 12.1.3 | [PrintedSharpFiniteRisks](measure/PrintedSharpFiniteRisks.lean) |
| 12.2.1 | [PrintedIntrinsicMetricClassification](measure/PrintedIntrinsicMetricClassification.lean) |

## Junction trees, transport, and eventual GCH

Use `bash verified/replay.sh transport` with the same Lean and Mathlib pins. This checks the named sources from a fresh project output directory; it does not certify a hosted submission.

| Book result | Endpoint source |
| --- | --- |
| 7.2.1 | [SharpRepairParametricBorelAccount](verified/SharpRepairParametricBorelAccount.lean) + [SharpRepairPhysicalAccount](verified/SharpRepairPhysicalAccount.lean) |
| 7.2.2 | [SharpRepairMovingWitness](verified/SharpRepairMovingWitness.lean) |
| 7.2.3 | [SharpRepairOneControl](verified/SharpRepairOneControl.lean) |
| 11.10.1 | [PrintedFiniteJunctionDefect](verified/PrintedFiniteJunctionDefect.lean) |
| 13.5.1 | [PrintedJunctionQuotaEntropy](verified/PrintedJunctionQuotaEntropy.lean) |
| 13.5.2 | [EntropyEnvelope](verified/EntropyEnvelope.lean) |
| 13.5.3 | [JaffeInvariantEntropyFinal](verified/JaffeInvariantEntropyFinal.lean) |
| 14.1.1 | [SharpRepairBound](verified/SharpRepairBound.lean) |
| 14.1.2 | [PrintedForbiddenEquivalenceExcision](verified/PrintedForbiddenEquivalenceExcision.lean) |
| 14.2.1 | [SimultaneousLocalTransfer](verified/SimultaneousLocalTransfer.lean) |
| 14.2.2 | [InvertibleDiffuseSampler](verified/InvertibleDiffuseSampler.lean) |
| 14.2.3 | [PrintedLocalSpatialCharts](verified/PrintedLocalSpatialCharts.lean) |
| 14.3.1 | [SlotsExact](verified/SlotsExact.lean) |
| 14.3.2 | [SharpRepairFrontierSharpScope](verified/SharpRepairFrontierSharpScope.lean) |
| 14.4.2 | [ComputedObstruction](verified/ComputedObstruction.lean) |
| 14.6.1 | [AnalyticDiffuseCase](verified/AnalyticDiffuseCase.lean) |
| 14.6.2 | [OddOrbitFullGroup](verified/OddOrbitFullGroup.lean) |
| 14.6.4 | [PrintedLocalCrossingMass](verified/PrintedLocalCrossingMass.lean) |
| 14.6.5 | [PrintedLocallyFiniteModels](verified/PrintedLocallyFiniteModels.lean) |
| 17.3.7 | [PackedEventualGCH](verified/PackedEventualGCH.lean) |

## Algebraic and relational universality

Use `bash verified/replay.sh universality` with the same Lean and Mathlib pins. This checks the named sources from a fresh project output directory; it does not certify a hosted submission.

| Book result | Endpoint source |
| --- | --- |
| 15.2.1 | [PrintedAbelianCyclicExhaustion](verified/PrintedAbelianCyclicExhaustion.lean) |
| 15.3.1 | [JointGroupsSortedSignatureExact](verified/JointGroupsSortedSignatureExact.lean) |
| 15.3.2 | [JointGroupsCommonPureInjectiveExact](verified/JointGroupsCommonPureInjectiveExact.lean) |
| 15.3.3 | [JointGroupsPrescribedCoefficientsExact](verified/JointGroupsPrescribedCoefficientsExact.lean) |
| 15.3.4 | [JointGroupsSortedPowerPaletteExact](verified/JointGroupsSortedPowerPaletteExact.lean) |
| 15.3.5 | [JointGroupsReadCoefficientsExact](verified/JointGroupsReadCoefficientsExact.lean) |
| 15.3.6 | [Tensor universality over countable PIDs](preserved-codex/1536/PID/Endpoints.lean#L76) · [Scope and verification](preserved-codex/1536/README.md) |
| 15.4.1 | [JointGroupsIntegralAlternationExact](verified/JointGroupsIntegralAlternationExact.lean) |
| 15.4.2 | [JointGroupsPrintedLiftExact](verified/JointGroupsPrintedLiftExact.lean) |
| 15.4.3 | [JointGroupsBoundedInternalExact](verified/JointGroupsBoundedInternalExact.lean) |
| 15.4.4 | [JointGroupsAlternatingUniversalityExact](verified/JointGroupsAlternatingUniversalityExact.lean) |
| 15.4.5 | [JointGroupsSmallDerivedExact](verified/JointGroupsSmallDerivedExact.lean) |
| 15.5.1 | [UnrestrictedRelationsExact](verified/UnrestrictedRelationsExact.lean) |
| 15.5.2 | [UniformArrayPackingExact](verified/UniformArrayPackingExact.lean) |
| 15.5.3 | [JointGroupsProductTransportExact](verified/JointGroupsProductTransportExact.lean) |
| 17.8.1 | [JointGroupsSimultaneousExact](verified/JointGroupsSimultaneousExact.lean) |
| 17.8.2 | [JointGroupsValencyPrueferExact](verified/JointGroupsValencyPrueferExact.lean) |

## Measure, transport, and decision rates

Run `bash verified/replay.sh measure-followup` to rebuild this lane from source on the pinned Lean and Mathlib. This is partial monograph coverage and not a hosted Palomar verdict.

| Book result | Endpoint source |
| --- | --- |
| 7.1.1 | [PrintedMarginalPrices](verified/followup/PrintedMarginalPrices.lean) |
| 7.3.1 | [PrintedSimultaneousImprovement](verified/followup/PrintedSimultaneousImprovement.lean) |
| 7.3.3 | [PrintedSeparateAccuracies](verified/followup/PrintedSeparateAccuracies.lean) |
| 7.4.1 | [PrintedJointOptimalLaws](verified/followup/PrintedJointOptimalLaws.lean) |
| 7.5.1 | [PrintedFinitePermutationPrices](verified/followup/PrintedFinitePermutationPrices.lean) |
| 7.5.2 | [PrintedWeightedLocalRank](verified/followup/PrintedWeightedLocalRank.lean) |
| 11.4.1 | [PrintedLocalMultiplicity1141](verified/followup/PrintedLocalMultiplicity1141.lean) |
| 12.2.2 | [PrintedSeparableMetricKernels](verified/followup/PrintedSeparableMetricKernels.lean) |
| 12.3.1 | [PrintedDecisionVertexCriterion](verified/followup/PrintedDecisionVertexCriterion.lean) |
| 12.3.2 | [PrintedThreeStateOdds](verified/followup/PrintedThreeStateOdds.lean) |
| 12.3.3 | [PrintedThresholdStability](verified/followup/PrintedThresholdStability.lean) |
| 12.4.1 | [FairCoinPrintedModelIdentity](verified/followup/FairCoinPrintedModelIdentity.lean) |
| 12.4.3 | [PrintedRandomTestingOdds](verified/followup/PrintedRandomTestingOdds.lean) |
| 12.4.4 | [PrintedOddsAdditiveSubgroups](verified/followup/PrintedOddsAdditiveSubgroups.lean) |
| 12.4.6 | [PrintedOddsForcedOnlyMarking](verified/followup/PrintedOddsForcedOnlyMarking.lean) |
| 12.4.8 | [PrintedBrierSecondMomentEndpoint](verified/followup/PrintedBrierSecondMomentEndpoint.lean) |
| 13.A.1 | [PrintedProductSwitches](verified/followup/PrintedProductSwitches.lean) |
| 13.A.2 | [PrimeCompactProductPermutation](verified/followup/PrimeCompactProductPermutation.lean) · [CompactPowerCancellation](verified/followup/CompactPowerCancellation.lean) · [CompactPrimeAndChoquetCancellation](verified/followup/CompactPrimeAndChoquetCancellation.lean) |
| 13.A.3 | [PrintedExtremeProducts](verified/followup/PrintedExtremeProducts.lean) |
| 14.5.1 | [FiniteReadReassortment](verified/followup/FiniteReadReassortment.lean) |
| 14.6.3 | [PrintedOrbitReconstruction](verified/followup/PrintedOrbitReconstruction.lean) |


## Rank uniformization, groups, and universality

Run `bash verified/replay.sh algebra-followup` to rebuild this lane from source on the pinned Lean and Mathlib. This is partial monograph coverage and not a hosted Palomar verdict.

| Book result | Endpoint source |
| --- | --- |
| 15.1.1 | [JointGroupsTablesTensorsGroupsExact](verified/followup/JointGroupsTablesTensorsGroupsExact.lean) |
| 15.4.6 | [JointGroupsCountableHostRestrictionsExact](verified/followup/JointGroupsCountableHostRestrictionsExact.lean) |
| 15.4.7 | [JointGroupsInterpolationWithoutClosureExact](verified/followup/JointGroupsInterpolationWithoutClosureExact.lean) |
| 15.6.2 | [JointGroupsOneIntervalExact](verified/followup/JointGroupsOneIntervalExact.lean) |
| 15.8.2 | [JointGroupsSmallQuotientExtensionNumbersExact](verified/followup/JointGroupsSmallQuotientExtensionNumbersExact.lean) |
| 16.1.1 | [WideRankUniformizationExact](verified/followup/WideRankUniformizationExact.lean) |
| 16.1.2 | [SimultaneousRankPackingExact](verified/followup/SimultaneousRankPackingExact.lean) |
| 16.1.3 | [EvaluatorEquivalenceExact](verified/followup/EvaluatorEquivalenceExact.lean) |
| 16.1.4 | [EvaluatorLocalObstructionExact](verified/followup/EvaluatorLocalObstructionExact.lean) |
| 16.2.2 | [KunenBorelShiftExact](verified/followup/KunenBorelShiftExact.lean) |
| 16.2.3 | [CoordinateLiteralPrimeBasisExact](verified/followup/CoordinateLiteralPrimeBasisExact.lean) |
| 16.2.4 | [LevelDivisionJointEvaluationExact](verified/followup/LevelDivisionJointEvaluationExact.lean) · [LevelDivisionAmbientBorelExact](verified/followup/LevelDivisionAmbientBorelExact.lean) |
| 16.2.5 | [SuccessiveRootsExact](verified/followup/SuccessiveRootsExact.lean) |
| 16.2.7 | [TopologicalBoundaryExact](verified/followup/TopologicalBoundaryExact.lean) |
| 16.4.1 | [MissingColorsExact](verified/followup/MissingColorsExact.lean) |
| 16.4.2 | [UnequalAxesExact](verified/followup/UnequalAxesExact.lean) |
| 16.4.5 | [A change of spectrum at a fixed host](preserved-codex/1645/src/JumpComplete1645.lean#L29-L30) | One actual Cohen Boolean-name extension under ground GCH, exact attained values on both guest-size intervals for all finite arities and printed tensor/group laws, and the ground counts. All four algebra constructions checked. [Verification](preserved-codex/1645/README.md) |
| 16.4.6 | [BinaryHostOmissionExact](verified/followup/BinaryHostOmissionExact.lean) |
| 16.4.7 | [OmittedGroupSimultaneousExact](verified/followup/OmittedGroupSimultaneousExact.lean) |
| 16.4.8 | [OmittedGroupPoolExact](verified/followup/OmittedGroupPoolExact.lean) · [OmittedGroupSimultaneousExact](verified/followup/OmittedGroupSimultaneousExact.lean) |
| 16.4.9 | [OmittedMetrizableGroupsExact](verified/followup/OmittedMetrizableGroupsExact.lean) |
| 17.6.5 | [HolyQuestionFourOneExact](verified/followup/HolyQuestionFourOneExact.lean) |
| 17.9.3 | [An additional range of host cardinals](group/AdditionalHosts.lean#L724) | One host for each printed tensor and group class when 2^&lt;κ = κ, including singular countable-cofinality strong limits. [Verification notes](preserved-codex/1793/README.md) |
| 17.9.4 | [Missing face tables](preserved-codex/1794-whole-missing-face-tables/src/IUOrdinaryFaces1794.lean#L15), [verification](preserved-codex/1794-whole-missing-face-tables/README.md) | In arbitrary represented transitive grounds, the exact tagged-face universality number for every finite arity in both Cohen regimes and the general guarded Boolean regime, on the whole ordinary hereditary-name valuation. |
| 17.14.1 | [Bounded-degree planar hosts](preserved-codex/17141/KoebeWork/Theorem17141.lean#L12-L19) | One countable connected induced host of finite degree for all countable planar guests of each finite degree bound; arbitrary ordinary-host conversion with cubic and subcubic quadratic bounds. Actual marked finite circle packing and continuous-arc planarity translation are proved. [Verification](preserved-codex/17141/README.md) |
| 17.10.1 | [Metric hosts](preserved-codex/17101/Endpoint.lean#L53-L57) | A common compact host iff uniform total boundedness; exact compact joint number 𝔡 and separable locally compact joint number 𝔠, all for the original isometric arrows. [Verification](preserved-codex/17101/README.md) |
| 17.9.7 | [ShkarinProblemSixExact](verified/followup/ShkarinProblemSixExact.lean) |
| 17.11.1 | [AntonyanFixedGroupHostsExact](verified/followup/AntonyanFixedGroupHostsExact.lean) |
| 17.12.1 | [DarjiMatheronCommonHostsExact](verified/followup/DarjiMatheronCommonHostsExact.lean) |
| 17.12.2 | [DarjiMatheronAnalyticExact](verified/followup/DarjiMatheronAnalyticExact.lean) |

## Joint test families and splitting rectangles

These two additional numbered results have been independently checked at their printed scope under Lean 4.35.0. The manuscript is unchanged.

| Book result | Endpoint source | Exact scope |
| --- | --- | --- |
| 18.2.2 | [A single family of tests](verified/synthesis-rectangles/IUEndUniversalPrintedCorollary.lean) | One canonical bank for every observation subset and target, exact simultaneous quota thresholds under one physical law, and the critical-jump converse. |
| 4.7.1 | [Splitting self-rectangles](verified/synthesis-rectangles/IUPrintedEgglestonSplittingSelfRectangleStock.lean) | Both the category and Haar-measure statements, including the full ordered off-diagonal rectangle. |

From the Lean directory, run `bash verified/replay.sh synthesis` or `bash verified/replay.sh rectangles`. Each lane ends with an import-only axiom check. Shared sources serve as dependencies; these coverage rows count only the two named results.

## Independently checked halfway batch

These sources use the existing pinned Lean toolchain. The manuscript is unchanged.

| Book result | Exact source endpoints |
| --- | --- |
| 4.5.1 | [IUPrintedTheorem451Stock-6989bb553e](verified/halfway/IUPrintedTheorem451Stock-6989bb553e.lean) |
| 4.5.2 | [IUPrintedTheorem452Stock-2cfe958f4e](verified/halfway/IUPrintedTheorem452Stock-2cfe958f4e.lean) |
| 4.6.1 | [IUPrintedForestCanonization461Stock-76a3151935](verified/halfway/IUPrintedForestCanonization461Stock-76a3151935.lean) |
| 4.7.2 | [IUFsigmaClosedNullPrinted472-be7754b7da](verified/halfway/IUFsigmaClosedNullPrinted472-be7754b7da.lean) |
| 18.4.1 | [IUEndNumberPrintedOccurrences-67853a9380](verified/halfway/IUEndNumberPrintedOccurrences-67853a9380.lean) |
| 18.4.2 | [IUEndBoundingPrinted-1213705ea9](verified/halfway/IUEndBoundingPrinted-1213705ea9.lean), [IUPrintedTFBounding-a53b25864c](verified/halfway/IUPrintedTFBounding-a53b25864c.lean) |
| 18.4.3 | [IUEndUnequalAxesAndCountableTests-11860ae7df](verified/halfway/IUEndUnequalAxesAndCountableTests-11860ae7df.lean) |
| 18.4.4 | [IUEndCompactPrinted1844-e4be9636ad](verified/halfway/IUEndCompactPrinted1844-e4be9636ad.lean) |

Replay groups with the existing verified/replay.sh script: halfway-colors, halfway-forest, halfway-rectangles, halfway-counts, halfway-table, halfway-compact.

## Independently checked halfway batch

These sources use the existing pinned Lean toolchain. The manuscript is unchanged.

| Book result | Exact source endpoints |
| --- | --- |
| 1.3.1 | [IUPrintedTheorem131Stock-9ea10a2631](verified/halfway/IUPrintedTheorem131Stock-9ea10a2631.lean) |
| 4.1.1 | [IUPrintedTheorem411Stock](verified/synthesis-rectangles/IUPrintedTheorem411Stock.lean) |
| 4.3.1 | [IUHeadlineFiberCanonizationClosedStock](verified/synthesis-rectangles/IUHeadlineFiberCanonizationClosedStock.lean) |
| 4.3.2 | [IUChapter4ClosedOrdinalCorollariesStock-93ecd2612b](verified/halfway/IUChapter4ClosedOrdinalCorollariesStock-93ecd2612b.lean) |
| 4.3.3 | [IUChapter4ClosedOrdinalCorollariesStock-93ecd2612b](verified/halfway/IUChapter4ClosedOrdinalCorollariesStock-93ecd2612b.lean) |
| 4.4.1 | [IUChapter4ClosedMeagerSpectrumStock-51238bf738](verified/halfway/IUChapter4ClosedMeagerSpectrumStock-51238bf738.lean) |
| 4.4.2 | [IUChapter4ClosedOrdinalCorollariesStock-93ecd2612b](verified/halfway/IUChapter4ClosedOrdinalCorollariesStock-93ecd2612b.lean) |
| 4.1.2 | [IUPrintedSingleMatchingDedupStock-6965f8048e](verified/halfway/IUPrintedSingleMatchingDedupStock-6965f8048e.lean), [IUPrintedPairedRawMatchingExactStock-0df2cee7dc](verified/halfway/IUPrintedPairedRawMatchingExactStock-0df2cee7dc.lean), [IUPrintedIndependentBorelDispatch-a0283806b3](verified/halfway/IUPrintedIndependentBorelDispatch-a0283806b3.lean), [IUPrintedIndependentDenseGdeltaStock-483cb06cf9](verified/halfway/IUPrintedIndependentDenseGdeltaStock-483cb06cf9.lean) |
| 4.2.1 | [PrintedAnchoredPlacementLiteralSource-af64b12f6c](verified/halfway/PrintedAnchoredPlacementLiteralSource-af64b12f6c.lean) |
| 4.4.3 | [IUCategoryNamedStabilizerQuotientStock-9398a84f23](verified/halfway/IUCategoryNamedStabilizerQuotientStock-9398a84f23.lean), [IUPrintedStabilizerJumpStock-bdc1e582cc](verified/halfway/IUPrintedStabilizerJumpStock-bdc1e582cc.lean) |
| 4.4.4 | [IUPrintedOrbitObstructionStock-f0ab25fc5d](verified/halfway/IUPrintedOrbitObstructionStock-f0ab25fc5d.lean) |
| 4.5.6 | [IUPrintedPlacingLevelsStock-72a33ea9a5](verified/halfway/IUPrintedPlacingLevelsStock-72a33ea9a5.lean) |
| 4.6.7 | [IUPrintedCompactRectangleCriterionStock-25a0beabd5](verified/halfway/IUPrintedCompactRectangleCriterionStock-25a0beabd5.lean) |
| 4.6.4 | [IUPrintedTFBounding-a53b25864c](verified/halfway/IUPrintedTFBounding-a53b25864c.lean) |
| 4.6.5 | [IUPrintedFreeCoordinateProductStock-d911244fbc](verified/halfway/IUPrintedFreeCoordinateProductStock-d911244fbc.lean) |
| 4.6.6 | [IUPrintedCompactProductFusionStock-cc339ba7de](verified/halfway/IUPrintedCompactProductFusionStock-cc339ba7de.lean) |
| 9.4.4 | [Nonmeager marked head restriction](marked/MarkedFinal.lean#L2763-L2777) | No reduction to EΠ on any nonmeager Borel restriction of the literal marked head relation, with no invariance assumption. [Verification](marked/MarkedRoster-9.4.4-9.4.6-9.4.9-verification.md) |
| 9.4.5 | [IUMarkedFreezeTheorem945Stock-1e7c87a18c](verified/halfway/IUMarkedFreezeTheorem945Stock-1e7c87a18c.lean) |
| 9.4.6 | [Pointwise countable product](marked/MarkedRank.lean#L146-L157) | A Borel PCP* relation on a literal restriction of a countable product, with countable raw class projections and no reduction to EΠ. [Verification](marked/MarkedRoster-9.4.4-9.4.6-9.4.9-verification.md) |
| 9.4.7 | [IUMarkedFreezeTheorem947Stock-c4f8d582cc](verified/halfway/IUMarkedFreezeTheorem947Stock-c4f8d582cc.lean), [IUMarkedFreezeTheorem947SpectrumStock-bc9600c3ee](verified/halfway/IUMarkedFreezeTheorem947SpectrumStock-bc9600c3ee.lean) |
| 9.4.8 | [IUMarkedFreezeTheorem948Stock-57db3563dd](verified/halfway/IUMarkedFreezeTheorem948Stock-57db3563dd.lean) |
| 9.4.9 | [Hyperfinite fibers over E₃](marked/MarkedFinal.lean#L2802-L2814) | One Borel graph and equivalence relation refining E₃ base comparison, with exact E₀ degree on each nonempty whole-class fiber and no reduction to E₃ × E₀. [Verification](marked/MarkedRoster-9.4.4-9.4.6-9.4.9-verification.md) |
| 9.4.10 | [BookLookup](marked/BookLookup.lean) | A single jointly Borel anchored classifier on the entire pullback incidence, from separate smoothness on each full fiber. |
| 9.4.11 | [UniversalSmoothFiberEnvelope-3e40bc87c0](verified/halfway/UniversalSmoothFiberEnvelope-3e40bc87c0.lean) |
| 9.4.12 | [SameGraphEnvelope-39ef71e810](verified/halfway/SameGraphEnvelope-39ef71e810.lean) |
| 9.4.13 | [BookLookup](marked/BookLookup.lean), [BookEThree](marked/BookEThree.lean) | The countable-factor anchored lookup, its hyperfinite specialization, and the concrete E₃ case. |
| 9.4.14 | [AllFriedmanStanleyRanks-bcc4b2d7e3](verified/halfway/AllFriedmanStanleyRanks-bcc4b2d7e3.lean) |
| 9.4.15 | [EPiSmooth](marked/EPiSmooth.lean) | The anchored lookup theorem for EΠ. |
| 10.2.1 | [IUPrinted1021OriginalValueOfInvariantConcentration](preserved-codex/1021-native/src/IUPrinted1021OriginalValueOfInvariantConcentration.lean#L60-L104), [verification](preserved-codex/1021-native/README.md) | The exact attained invariant-concentration value with one fixed marginal, every finite rational-price test, the full-success equivalence, and the full-band fibre formula |
| 10.3.1 | [PrintedIndependentObservations-ea2489dbed](verified/halfway/PrintedIndependentObservations-ea2489dbed.lean) |
| 10.3.2 | [PrintedBothMarginalGraphDistance-328d65cd3d](verified/halfway/PrintedBothMarginalGraphDistance-328d65cd3d.lean) |
| 10.3.3 | [PrintedEveryFiniteBudget-49e90deec5](verified/halfway/PrintedEveryFiniteBudget-49e90deec5.lean) |
| 11.4.2 | [PrintedComparison1142-a74333b86d](verified/halfway/PrintedComparison1142-a74333b86d.lean) |
| 11.4.4 | [PrintedStandardObservations1144-3cfe967f00](verified/halfway/PrintedStandardObservations1144-3cfe967f00.lean) |
| 11.4.5 | [PrintedIndependentComplements1145-cc16764c65](verified/halfway/PrintedIndependentComplements1145-cc16764c65.lean) |
| 11.7.3 | [PrintedUniversalPureBand1173-8b759a20f2](verified/halfway/PrintedUniversalPureBand1173-8b759a20f2.lean), [PrintedPureBandGlobalLiftBridge1173-1b11332a04](verified/halfway/PrintedPureBandGlobalLiftBridge1173-1b11332a04.lean) |
| 11.9.1 | [PrintedCompactRadonKernel-d6badc640b](verified/halfway/PrintedCompactRadonKernel-d6badc640b.lean) |
| 11.9.2 | [PrintedSignedAtomTransport-879f97e16e](verified/halfway/PrintedSignedAtomTransport-879f97e16e.lean) |
| 11.9.3 | [PrintedSignedAtomCompactSingleValuedChart-bcfae1eb0f](verified/halfway/PrintedSignedAtomCompactSingleValuedChart-bcfae1eb0f.lean) |
| 11.9.4 | [PrintedDalesPlebanekCompactDual-a4ce91a175](verified/halfway/PrintedDalesPlebanekCompactDual-a4ce91a175.lean) |
| 11.9.5 | [PrintedPositiveCompactCoinTail-66c5022ff4](verified/halfway/PrintedPositiveCompactCoinTail-66c5022ff4.lean) |
| 11.9.6 | [PrintedCorsonBanachEmbeddingExclusion-c1107775d1](verified/halfway/PrintedCorsonBanachEmbeddingExclusion-c1107775d1.lean) |
| 11.9.7 | [PrintedAvilesUnitCubeBanachLattice-aedcd8d736](verified/halfway/PrintedAvilesUnitCubeBanachLattice-aedcd8d736.lean) |
| 11.11.1 | [PrintedGraphAlternativesLiteral-2b73004c29](verified/halfway/PrintedGraphAlternativesLiteral-2b73004c29.lean) |
| 12.4.2 | [PrintedCostChoosingOnesPrior-cb8f47609b](verified/halfway/PrintedCostChoosingOnesPrior-cb8f47609b.lean) |
| 12.4.5 | [PrintedSingularPriors-b55e549c82](verified/halfway/PrintedSingularPriors-b55e549c82.lean) |
| 12.4.7 | [PrintedAllAndDistributedRankRates-f93cb905ce](verified/halfway/PrintedAllAndDistributedRankRates-f93cb905ce.lean), [PrintedSlowRankStability-7fb7c806a8](verified/halfway/PrintedSlowRankStability-7fb7c806a8.lean) |
| 16.2.1 | [IUPrintedBorelTensorEquivalenceStock-a89396c30e](verified/halfway/IUPrintedBorelTensorEquivalenceStock-a89396c30e.lean), [IUPrintedBorelTensorAlternateWrapStock-186fb78f39](verified/halfway/IUPrintedBorelTensorAlternateWrapStock-186fb78f39.lean), [IUPrintedBorelTensorFamilyWrapStock-93c9caadda](verified/halfway/IUPrintedBorelTensorFamilyWrapStock-93c9caadda.lean) |
| 16.2.8 | [IUPrintedBorelHostGroupVarietyStock-bab6ee6df2](verified/halfway/IUPrintedBorelHostGroupVarietyStock-bab6ee6df2.lean) |
| 16.2.9 | [IUPrintedFieldcutFinalExactStock-1bb5cc90db](verified/halfway/IUPrintedFieldcutFinalExactStock-1bb5cc90db.lean) |
| 18.1.1 | [IUEndExactFullBiconditional-f8601c933b](verified/halfway/IUEndExactFullBiconditional-f8601c933b.lean) |
| 18.2.1 | [IUEndMenuPrintedCorollary](verified/synthesis-rectangles/IUEndMenuPrintedCorollary.lean) |
| 18.3.1 | [CountableJunctionCanonicalExports-995b6c0f78](verified/halfway/CountableJunctionCanonicalExports-995b6c0f78.lean) |

Replay groups with the existing verified/replay.sh script: halfway-axis, halfway-matching, halfway-placement, halfway-stabilizers, halfway-forest-bounds, halfway-compact-products, halfway-marked-freeze, halfway-smooth, halfway-graphs, halfway-ranks, halfway-graphs-marginals, halfway-relative-measure, halfway-pure-band, halfway-measure-geometry, halfway-graph-alternatives, halfway-prior-cost, halfway-tensor, halfway-host, halfway-fieldcuts, halfway-menu, halfway-junction.

## Open joining follow-up

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 10.4.2 | [IUPrintedOpenJoining1042](verified/post-halfway/IUPrintedOpenJoining1042.lean) | Open-section feasibility and Borel-law uniformization for the fixed family of simultaneously translation-invariant Haar self-couplings. |

Replay from the Lean directory with `bash verified/replay.sh post-halfway-open-joining`.

## Post-halfway invariants

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 2.1.2 | [IUPrintedRowTwoFieldObstruction212](verified/post-halfway/IUPrintedRowTwoFieldObstruction212.lean) | Actual countable product of finite flips, with both invariant Borel choice obstructions under the prescribed conull and comeager conditions. |
| 8.6.4 | [IUPrintedGenericRelativeRandomness864](verified/post-halfway/IUPrintedGenericRelativeRandomness864.lean) | Actual relative randomness and genericity on an invariant Borel domain, with the specified translated fair and residual laws, in ZFC. |
| 8.7.1 | [IUPrintedFiniteSupport871](verified/post-halfway/IUPrintedFiniteSupport871.lean) | Under ordinary AD, dependence on an initial finite segment of the actual Turing degrees for the prescribed arbitrary countable-class quotient; fair product almost everywhere. |
| 9.10.2 | [IUPrintedIdealNormDichotomy9102](verified/post-halfway/IUPrintedIdealNormDichotomy9102.lean) | All five arms of the norm dichotomy for the actual analytic P-ideal joining setup, at the printed law and finite p scopes. |

Replay from the Lean directory with `bash verified/replay.sh post-halfway-invariants`.

## Small forcing and finite-flip selection

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 17.7.1 | [IUPrintedSmallForcing1771](verified/post-halfway/IUPrintedSmallForcing1771.lean) | Ordinary universal host number is preserved under the exact printed small-forcing and ground-cardinal arithmetic hypotheses. |
| 9.5.1 | [IUHyperfiniteFlipsExact951Stock](verified/post-halfway/IUHyperfiniteFlipsExact951Stock.lean) | Every Borel field of positive fair-coin sections over a hyperfinite equivalence relation has a total Borel selector modulo finite flips. |

Replay from the Lean directory with `bash verified/replay.sh post-halfway-small-forcing` and `bash verified/replay.sh post-halfway-invariants`, respectively.

## Ideal choice and coherent schedules

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 9.10.1 | [IUPrintedIdealChoice9101](verified/post-halfway/IUPrintedIdealChoice9101.lean) | Exact analytic P-ideal classification of EC, M and C by the finite-modulo case, and K by nowhere tallness. |
| 10.4.1 | [IUPrintedCoherentSchedules1041](verified/post-halfway/IUPrintedCoherentSchedules1041.lean) | Coherent schedules for invariant Borel narrow coupling laws with the stated fixed marginals, including all countable events on one law. |

Replay from the Lean directory with `bash verified/replay.sh post-halfway-ideal-choice` and `bash verified/replay.sh post-halfway-coherent-schedules`, respectively.

## Degree laws and previously checked results

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 8.1.1 | [IUPrintedDegreeLaws855Fused](verified/post-halfway/IUPrintedDegreeLaws855Fused.lean) | Cone dichotomy with the exact mutually exclusive cone branches, Martin image equality and strict Rudin–Keisler/Borel probability representation. |
| 8.3.1 | [IUPrintedDegreeLaws855Fused](verified/post-halfway/IUPrintedDegreeLaws855Fused.lean) | Finite-slice control and exclusive single-degree dichotomy, with ordinary AD explicitly bound. |
| 8.5.3 | [IUPrintedDegreeLaws855Fused](verified/post-halfway/IUPrintedDegreeLaws855Fused.lean) | Translation to the exact translated Lebesgue law and both equivalent arbitrary-degree-map obstruction formulations. |
| 8.5.4 | [IUPrintedDegreeLaws855Fused](verified/post-halfway/IUPrintedDegreeLaws855Fused.lean) | Diffuse Borel probability for the literal associated ideal and actual random quotient via an order isomorphism. |
| 8.5.5 | [IUPrintedDegreeLaws855Fused](verified/post-halfway/IUPrintedDegreeLaws855Fused.lean) | No common nonprincipal predecessor with Martin's measure or with an arbitrary Borel-induced law on the actual degree set. |
| 10.6.1 | [IUIntermediateAttainment1061Stock](verified/post-halfway/IUIntermediateAttainment1061Stock.lean) | Exact equivalence between equality for all marginals, simultaneous attainment, and pointwise observable compatibility plus positive matching. Both measurable and universally measurable relation cases. |
| 10.6.2 | [IUCompleteComponents1062Stock](verified/post-halfway/IUCompleteComponents1062Stock.lean) | For arbitrary analytic bipartite relations, the all-marginals attained coupling/compatible Borel-pair identity iff the exact three-edge completion rule holds. |
| 10.7.1 (`new:dec:readout`) | [Corrected finite readout](preserved-codex/1071-corrected/IU1071Corrected.lean#L748-L797) | One Borel tag injective on the full specified carrier, one finite table before every fixed mask, and simultaneous bit recovery for all pairs off the exceptional set, for total Borel, partial Borel and partial oracle readouts. [Verification](preserved-codex/1071-corrected/README.md) |
| 10.7.2 | [Unary payload](preserved-codex/1072-actual/IU1072Actual.lean#L94-L116) | Original invariant Borel unary family and generic recovery, with the corrected §10.7.1 total-Borel one-record premise now proved. Includes the prescribed-enumeration variant. [Verification](preserved-codex/1072-actual/README.md) |
| 10.7.3 | [Thin-versus-stable dichotomy](preserved-codex/1073-actual/IU1073Actual.lean#L22-L35) | Original dichotomy for actual countable Borel equivalence relations and Borel homomorphisms, with mutual exclusion and fixed-base confinement. Uses the now-checked exact §10.7.2 projection. [Verification](preserved-codex/1073-actual/README.md) |
| 10.7.4 | [Thomas’s strong universality question](preserved-codex/1074/IU1074.lean#L116-L139) | Every Borel probability on a countable Borel equivalence relation admits an invariant Borel conull restriction with no countable-to-one Borel homomorphism from Turing equivalence. The restriction is not weakly universal, and no countable Borel equivalence relation is strongly universal. [Verification](preserved-codex/1074/README.md) |
| 9.2.3 | [Refinement](preserved-codex/923/src/IU923Refinement.lean#L49-L50) | From any legal hyperarithmetic condition and invariant lightface Δ¹₁ field, each of the three printed largeness hypotheses yields a literal hyperarithmetic extension and one hyperarithmetic point common to its entire F-saturation. [Verification](preserved-codex/923/README.md) |
| 10.8.2 | [Reading the reals of the source model](preserved-codex/1082/src/IUFixed1082.lean#L135-L160) | For countable transitive models of one fixed finite ZFC fragment, every weak Borel reduction puts all source-model reals in the target random extension on one conull set. The omitted-real obstruction and internal first-uncountable-ordinal comparison follow. [Verification](preserved-codex/1082/README.md) |
| 10.8.3 | [The classical null ideal is model-dependent](preserved-codex/1083/src/IU1083Fixed.lean#L52-L67) | Over any countable transitive ground satisfying the fixed finite ZFC fragment: a Cohen extension obstructs weak reduction, and a continuous continuum family has pairwise incomparable random relations, common Cohen extensions, and unchanged ordinals and cardinals. Uses the ordinary null ideal and preserves full ZFC when the ground satisfies it. [Verification](preserved-codex/1083/README.md) |
| 10.A.1 | [IUPrintedPredictionChange10A1Stock](verified/post-halfway/IUPrintedPredictionChange10A1Stock.lean) | Square-summable changes in actual finite-digit conditional predictions under the same label-recovery property and a countable Borel equivalence. |
| 10.A.2 | [IUSpectralStraightening10A2Stock](verified/post-halfway/IUSpectralStraightening10A2Stock.lean) | For a finite symmetric probability-preserving family with actual scalar spectral gap, almost-sure edgewise ℓ² increments imply deterministic ℓ² straightening. |
| 10.A.3 | [IUPrintedDyadicHaarSpectralGap10A3Fused](verified/post-halfway/IUPrintedDyadicHaarSpectralGap10A3Fused.lean) | Actual dyadic Haar spectral gap for simultaneous coordinate translations and signed integral shears, with the nonzero mod-two marker and optional transitive finite prefix. |
| 10.A.4 | [Dyadic finite-lift spectral gap](verified/post-halfway/IUPrintedDegreeLaws855Fused.lean#L2373-L2454) | Positive gap on finitely many ergodic components; if `k < 2^d − 2`, one Borel label on `(X,i)` works for all directions on a common conull set. The exact public source through the endpoint passed Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (exit 0; `propext`, `Classical.choice`, `Quot.sound` only). |
| 10.B.1 | [Random representatives in a collapse](preserved-codex/10B1/src/RCEndpoint.lean#L76-L99) | All three equivalent randomness/cone conditions, the diffuse random-algebra implication, and the exact fixed-ground-parameter translation characterization in ordinary ZFC Boolean-name semantics. [Verification](preserved-codex/10B1/README.md) |

Replay from the Lean directory with `bash verified/replay.sh post-halfway-degree-laws` and `bash verified/replay.sh post-halfway-named-history`.

## Signed measures, entropy and compact choice

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 11.8.4 | [PrintedSingularMassBoundary1184](verified/post-halfway/PrintedSingularMassBoundary1184.lean) | Signed dual singular mass equality along any nonempty weak-star compact convex body and its exact attainment boundary; equivalence of principal controls and of the generated bands under control. |
| 11.8.5 | [PrintedBanachLatticePrincipalBands1185](verified/post-halfway/PrintedBanachLatticePrincipalBands1185.lean) | Weak-star closure of every actual principal dual band iff the predual norm is order-continuous, using the full directed-net notion. |
| 16.5.1 | [IUPrintedEntropyExactStock](verified/post-halfway/IUPrintedEntropyExactStock.lean) | The exact entropy of a measurable set system: word-covering rate, attained convex minimum, the countable and full variational values, reciprocal certificate, uniqueness at finite value, and finite-cover criterion. |
| 9.6.1 | [IUPrintedCompactChoice9697Fused](verified/post-halfway/IUPrintedCompactChoice9697Fused.lean) | Compact incompatibility, actual continuous obstruction, and the complete fixed-hyperfinite positive code class. |
| 9.7.1 | [IUPrintedCompactChoice9697Fused](verified/post-halfway/IUPrintedCompactChoice9697Fused.lean) | Strict and randomized invariant choice via exact intersection-number thresholds and the full raw-code complexity classification. |

Replay from the Lean directory with `bash verified/replay.sh post-halfway-measure-entropy` and `bash verified/replay.sh post-halfway-compact-choice`.

## Active-middle universality

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 15.9.1 | [IUPrintedCentralDeletionExtension1591](verified/post-halfway/IUPrintedCentralDeletionExtension1591.lean) | The exact central deletion extension universality number, unrestricted-host lower bound and both Borel/Kunen equivalences, with ordinary abstract embeddings. |
| 15.9.2 | [IUPrintedBrunnianSupportExactStock](verified/post-halfway/IUPrintedBrunnianSupportExactStock.lean) | Trivial Brunnian subgroups above the nilpotency class, normal generation by the small-support kernel intersections, and finite generation on each finite marked section. |
| 15.11.1 | [IUPrintedActiveMiddleUniversalityExactStock](verified/post-halfway/IUPrintedActiveMiddleUniversalityExactStock.lean) | The actual finite-active-middle host numbers for associative and Lie algebras, both internal rank-one and unrestricted class-three targets and arbitrary-host lower bounds. |
| 15.11.2 | [IUPrintedActiveMiddleCoreExactStock](verified/post-halfway/IUPrintedActiveMiddleCoreExactStock.lean) | The active-middle core for the associative and Lie cases: the splitting and finite quotient for the induced operations, the bound on the dimension of the cube, and the central-term freedom. |
| 15.11.3 | [IUPrintedGroupActiveMiddle15113](verified/post-halfway/IUPrintedGroupActiveMiddle15113.lean) | The exponent-p class-three group transfer for prime p>3, with the literal middle rank and exact two internal versus one external case. |

Replay from the Lean directory with `bash verified/replay.sh post-halfway-active-middle`.

## Joint-class coloring and placement

| Printed claim | Lean modules | Scope |
| --- | --- | --- |
| 18.7.1 | [IUEndJointArrowPlain1871](verified/post-halfway/IUEndJointArrowPlain1871.lean), [IUEndJointArrowNativeEquivalence1871](verified/post-halfway/IUEndJointArrowNativeEquivalence1871.lean), [IUEndJointArrowBank1871](verified/post-halfway/IUEndJointArrowBank1871.lean) | Original all-family Borel coloring versus actual interval-arrow and exact placement; both fixed-solution and one coherent prechosen physical translation-bank equivalences. |
| 18.7.2 | [IUEndJointColorPrinted1872](verified/post-halfway/IUEndJointColorPrinted1872.lean) | Exactly sharp r(d,b)-color bound on the proper J_b copy in a joint class, with standard Borel targets and the original four fixed-answer contracts. |

Replay from the Lean directory with `bash verified/replay.sh post-halfway-joint-class`.

## Finite-marginal determination

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 8.6.1 | [IUPrintedFiniteMarginals861Exact](verified/post-halfway/IUPrintedFiniteMarginals861Exact.lean) · [IU861NativePrinted, arbitrary membership models](preserved-codex/862-native-absorption/FINITE-MARGINALS-INTERNAL-WHOLE.md) | Under the stated determinacy and marginal-representation hypotheses, the actual countable product induces an ultrafilter on sequences of Turing degrees, with the prescribed ordered finite initial marginals; any ultrafilter with those marginals is equal to it. The internal proof constructs the actual representative-product law and finite tensor roster on the same model, including models with nonstandard natural numbers. |

See [the strict replay instructions](verified/post-halfway/FiniteMarginals861-replay.md).

## Insertion of one potential

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 10.5.1 | [IUPrintedInsertionOfOnePotential1051](verified/post-halfway/IUPrintedInsertionOfOnePotential1051.lean) | Bounded Borel insertion on any standard Borel space with a Borel extended nonnegative cost, zero diagonal and the triangle inequality. The squeeze and cost inequalities hold pointwise. |

See [the strict replay instructions](verified/post-halfway/Insertion1051-replay.md).

## Marked-roster lookup

| Printed claim | Lean module | Scope |
| --- | --- | --- |
| 9.4.3 | [IUPrintedMarkedRosterLookup943Exact](marked/IUPrintedMarkedRosterLookup943Exact.lean) | Every invariant Borel field of nonempty countable sets of reals for a relation Borel reducible to EΠ has a nonempty invariant Borel thinning and a Borel enumeration by actual reals. The whole ordered code takes only countably many values on each original class. |

See [the strict replay instructions](marked/MarkedRosterLookup943-replay.md).

## Earlier complete results now indexed

| Printed claim | Lean endpoint | Scope and verification notes |
| --- | --- | --- |
| 11.7.2 | [Lean source](measure/MeasureSigmaJoin.lean) | The three σ-join equivalences, with the block trace and generation conclusions. [Package notes](measure/README.md) |
| 13.1.1 (`geo:l:prices`) | [Quota feasibility](transport/QuotaFeas.lean#L177-L190), [quota prices](transport/QuotaDual.lean#L26-L34), [affine mixing](verified/synthesis-rectangles/IUEndExactNativeSpine.lean#L776-L784), [opposite quotas](transport/ScheduleSigned.lean#L87-L114) | The finite rational support tests characterize feasibility; the primal maximum is attained and equals the infimum of rational multiplier prices. A continuous equality is the pair of opposite quotas. [Existing quota source pins](preserved-codex/1331/public.tsv#L1-L4), [affinity source pin](preserved-codex/1861/receipt/public.tsv#L271), and [signed dependency build record](preserved-codex/1331/receipts/missing.log#L1-L2). Index only; no new proof or replay. |
| 13.2.1 (`geo:hall-t:cuts`) | [Weighted Hall cuts](transport/HallOpen.lean#L24-L47), [data-only Borel certificates](transport/HallOpenData.lean#L93-L114) | The attained coupling maximum equals the open-chain infimum and the minimum over bounded Borel integer prices dominating the score at every point. Both the value and the minimizing prices depend Borelly only on the marginals and compact levels. [Existing source pins](preserved-codex/1331/public.tsv#L36-L40) and [data dependency build record](preserved-codex/1331/receipts/missing.log#L3-L4). Index only; no new proof or replay. |
| 13.3.2 | [Lean source](transport-endpoints/measurable-tests/BorelTests.lean) | Measurable tests for unrestricted and diffuse Borel relations. [Package notes](transport-endpoints/README.md) |
| 13.4.1 | [Lean source](transport/Chapter13MomentPricing.lean) | Compact restrictions and modified prices for moment schedules. [Package notes](transport/README.md) |
| 14.4.1 | [Lean source](transport-endpoints/one-target/OneTargetFairCantor.lean) | One target: fair-Cantor realization, exact worst-shortfall equalities, and the three equivalent conditions. [Package notes](transport-endpoints/README.md) |
| 15.12.1 (`uni:mb:main`) | [Main theorem](verified/post-halfway/IUPrinted15121Main.lean#L12) | Same attained host number for both ordinary classes and both separate complete theories; both theories are countably categorical for nontrivial generators. [Replay and axiom record](verified/post-halfway/IUPrinted15121Main-verification.md). |
| 15.12.2 (`uni:mb:key`) | [Universal detector](preserved-codex/15123/src/IUPrinted15122PrintedUniversalDetectorActualOrdinaryBooleanPowerEmbedding.lean#L150-L165) | For a finite algebra in a congruence-modular variety with nonzero total commutator, one positive finite `r`, chosen before the nontrivial Boolean algebras and the ordinary embedding, sends every `A[B] ↪ A[C]` to a unital embedding `B ↪ C^r`. The original Lean 4.35.0 receipt summary records exit 0 for this exact module, with the standard axioms and nonfatal lints. [Source pin](preserved-codex/15124/order.tsv#L21) and [checked direct consumer](preserved-codex/15123/log/15.log). Index only; no new proof or replay. |
| 17.3.2 (`uni:val:cover`) | [Small covers](sparse/SmallCovers.lean#L182), [finite-successor bound](sparse/SmallCovers.lean#L204) | The inclusion-cofinal family of subsets of size at most `r` has size at most `a^θ` in the printed aleph interval, and at most `a` for a finite successor of `θ`. [Existing source manifest](preserved-codex/15613/public.tsv#L3) and [compiler record](preserved-codex/15613/receipts/public.log#L8). Index only; no new proof or replay. |
| 17.3.3 (`uni:val:reals`) | [Tail-budget equivalence](valency/SmallCoverEndpoints.lean#L61), [independent-pool minimum](valency/SmallCoverTailMinimum.lean#L69), [real specialization](verified/JointGroupsNaturalBudgetsExact.lean#L74) | In the printed ambient range `0 ≤ ρ ≤ λ`, one cutoff gives the exact covering budgets on every later tail. At `ρ = λ` this gives the minimum over the independent description pools, including the real case at `θ = ℵ₀`. [Existing source manifest](preserved-codex/15613/public.tsv#L90-L92) and [compiler records](preserved-codex/15613/receipts/public.log#L90-L92). Index only; no new proof or replay. |
| 17.4.6 | [Lean source](sparse/SparseAligned.lean) | Exact induced and isometric budgets for the aligned sparse class, with the internal and arbitrary-host bounds. [Package notes](sparse/README.md) |
| 17.5.1 | [Lean source](sparse/StrongReflection.lean) | Strong reflection from a single universal host at a singular cardinal to eventual local universality. [Package notes](sparse/README.md) |
| 17.5.2 | [Lean source](sparse/TwoPositionExactTheorem.lean) | Two-position equivalence at countable cofinality and under the printed uncountable accumulation condition; exact consecutive-layer reduction. [Package notes](sparse/README.md) |
| 17.5.3 | [Lean source](sparse/TwoPositionColorAmalgamationJoin.lean) | One colored, labeled host with the printed per-color degree caps. [Package notes](sparse/README.md) |
| 8.5.2 | [IU852FO.printed_bounding_8_5_2](preserved-codex/852-whole/src/S852Final.lean#L12) | One eventual bound for all representatives at law-many fibers in the original internal model under AD, with the sampler constructed rather than assumed. [Exact verification](preserved-codex/852-whole/README.md). |
| 8.8.5 | [IU885Whole](preserved-codex/885-whole/src/IU885Whole.lean#L16) | Actual same-model fair and Lebesgue laws, representation, extraction, ordinary and Borel-lift equivalences, and fair-quotient minimality under the original internal AD. [Exact verification](preserved-codex/885-whole/README.md). |

| 8.6.3 | [IU863.printed_inverse_fibers_8_6_3](preserved-codex/863-whole/src/IU863InverseComplete.lean#L48) | Both inverse-fiber assertions for the original internal graph and Martin-to-fair law under AD in arbitrary membership models. [Verification](preserved-codex/863-whole/README.md). |

| 4.10.3 | [IU4103.simultaneousAttainment](preserved-codex/4103-whole/src/IU4103SimultaneousAttainment.lean#L14) | One family realizes all least residual bounds at once under either printed alternative, on the original internal-AD tower. [Verification](preserved-codex/4103-whole/README.md). |

## Separately replayed source packages

These are complete proof packages at the original printed scope. Their sources are preserved separately from the main replay script; follow each package's verification notes and pins.

| Printed claim | Lean endpoint | Scope and verification notes |
| --- | --- | --- |
| 2.1.1 | [Least finite supports](preserved-codex/211/src/IU211Rowcore.lean#L118) | Both original row actions under probability and category, common least supports, and simultaneous conditional Borel versions. [Proof and verification](preserved-codex/211/README.md) |
| 3.4.1 | [Lean source](preserved-pro/341/src/GregoryAudit.lean) | Gregory's theorem on the actual marked model, including the two Γ arguments and ordered read. [Package notes](preserved-pro/341/README.md) |
| 3.4.2 | [Countability hull](preserved-pro/341/src/IUGregoryActualPrintedCountabilityHullCodeFreeEndpoint.lean), [Borel code](preserved-pro/341/src/IUGregoryBorelForceCompiler.lean#L186), [sentence](preserved-pro/341/src/IUGregoryActualBorelHullSentenceGroundValue.lean#L12) | Already checked in the preserved Gregory package: Borel hull, and the single infinitary sentence for an arbitrary Borel set. [Existing verification notes](preserved-pro/341/README.md) |
| 3.6.1 (`ce:thm:singlerows`) | [Single rows for countable structures](preserved-codex/361/src/IU361ActualSingleRows.lean#L50) | The actual mask ideal for Borel countable-structure readings up to isomorphism, both symmetries and both typicality laws, including constancy from all invisible singleton rows for permutations. [Sources and verification](preserved-codex/361/README.md) |
| 3.7.1 | [Failure of the intermediate diagram](preserved-codex/371/src/IUShaniDiagram.lean#L39) | The literal filter relation at every finite height, failure of generic factorization through every lower truncation, and the original two-map downward factorization, including height two. [Verification notes](preserved-codex/371/README.md) |
| 3.7.2 | [The largest classifiable observation](preserved-codex/372/src/IU372Actual.lean#L26) | Every classifiable Borel observation factors generically through the literal truncation, and a total Borel observer recovers that truncation generically, including its default and the constant height-two case. [Sources and verification](preserved-codex/372/README.md) |
| 6.1.1 | [A sharp bound for hereditarily countable objects](preserved-codex/611-whole-hereditarily-countable/IU611WholeQHC.lean#L58) | In actual ZF+AD⁺, for every subset of the hereditarily countable sets, proves all three equivalent conditions: no injection of the eventual-equality quotient, one well-ordering assignment on the transitive closures, and an injection into the countable subsets of ω₁. The countable-subset bound is attained. [Exact verification](preserved-codex/611-whole-hereditarily-countable/README.md). |
| 8.10.1 | [Finite detection: internal ZF+AD](preserved-codex/8101-whole-finite-detection/src/IU8101Printed.lean#L11), [ordinary ZFC](preserved-codex/8101-ordinary-finite-detection/src/Printed8101.lean) | Both category and completed product probability, each with pointwise countable negligible-prefix cover iff eventual ergodicity and Borel representation on every admissible head. The internal ZF+AD result and the separate ordinary ZFC result use the corresponding original product quotient. [Exact verification](preserved-codex/8101-whole-finite-detection/README.md). |
| 8.10.2 | [Laws with absolutely continuous finite marginals](preserved-codex/8102/Printed8102.lean#L134-L148) | On the actual product quotient, eventual ergodicity is equivalent to finite-marginal absolute continuity implying full absolute continuity for every Borel quotient probability. The Borel and measurable quotients both have the unique head density formula, including finite positive laws. Ordinary ZFC; [verification](preserved-codex/8102/README.md). |
| 2.5.1 | [Eventual equality](preserved-codex/251/src/IU251IdealPrime.lean#L27-L33) | Both eventual equality and its countable power are prime to every analytic idealistic target in the printed sense. Each Borel homomorphism maps a continuous injective self-reduction copy into one target class. [Verification](preserved-codex/251/README.md) |
| 2.5.2 | [The analytic idealistic obstruction](preserved-codex/252/src/IU252AnalyticObstruction.lean#L9-L24) | Eventual equality admits no Borel reduction to any idealistic analytic equivalence relation in the printed sense, even when the target relation is not Borel. [Verification](preserved-codex/252/README.md) |
| 2.5.4 | [A common point of positive sections](preserved-codex/254/src/IU254IdealField.lean#L14-L26) | For both the one-column and ℕ-column arrays, the printed invariant ideal hypotheses and analytic positive sections yield one continuous injection preserving and reflecting equality in each cell, with one point in all selected sections. [Verification](preserved-codex/254/README.md) |
| 4.8.2 | [High targets](preserved-codex/482/src/IU482PrintedHighTargets.lean#L19-L20) | A Borel equivalence relation above each countable potential-rank bound, not essentially hyperfinite and prime to no equivalence relation with at least two classes. The proof constructs the two incomparable summands and discharges harmonic nonclassification. [Verification](preserved-codex/482/README.md) |
| 4.9.1 | [Free bits in every column](preserved-codex/491/src/IU491FreeBits.lean#L15-L34) | Every nonmeager or positive-Haar Borel set contains a cube with infinitely many free bits in every column. Both effective versions yield a hyperarithmetic partial assignment, including the free mask. [Verification](preserved-codex/491/README.md) |
| 4.9.2 | [Prime extensions](preserved-codex/492/src/IU492PrimeExtensions.lean#L61) | Strict Borel extension, exact-column copies in every prescribed large Borel set, and separate typical classes and one common copy for a countable family. [Verification notes](preserved-codex/492/README.md) |
| 4.9.3 (`jp:jump`) | [One cofinal chain](preserved-codex/493/src/IU493OneCofinalChain.lean#L19) | The original strict cofinal chain, both large-set retention readings, individual and countable-product primeness, and the monotone strict degree jump with strict Wadge comparison on that same jump graph. [Sources and verification](preserved-codex/493/README.md) |
| 4.5.3 | [Forced types](verified/post-halfway/IUPrintedTheorem453Stock.lean#L77) | Forced lower alphabet at every countable height and exact finite-height attainment for every prescribed placement. [Verification](verified/reports/chapter-4-5-original/README.md) |
| 4.5.4 | [Exact numbers of colors](verified/post-halfway/IUPrintedDegreeCNFExactStock.lean#L164), [Module 2](verified/post-halfway/IUPrintedTheorem454Stock.lean#L24), [Module 3](verified/post-halfway/IUPrintedPairDegreeStandardPalettesStock.lean#L58), [Module 4](verified/post-halfway/IUPrintedFinitePairDegreeStock.lean#L14) | Both finite-palette Cantor-normal-form branches, sharp standard Borel bounds, and simultaneous countable families on one restriction. [Verification](verified/reports/chapter-4-5-original/README.md) |
| 4.5.5 | [Erasing levels](verified/post-halfway/IUPrintedTheorem455Stock.lean#L90) | One Borel compression with the exact first-difference rank and both inclusion comparisons. [Verification](verified/reports/chapter-4-5-original/README.md) |
| 4.5.8 | [Compression of comparable differences](verified/post-halfway/IUPrintedTheorem458Stock.lean#L34) | Smoothness for empty retained support; otherwise the exact retained height with all first differences incomparable. [Verification](verified/reports/chapter-4-5-original/README.md) |
| 4.5.9 | [Transfer of a limit level](verified/post-halfway/IUPrintedLimitTransferPlacementStock.lean#L14), [Second clause](verified/post-halfway/IUPrintedTheorem459CompressionStock.lean#L49) | Both placement and compression at a retained limit, using the printed typed-path comparison. [Verification](verified/reports/chapter-4-5-original/README.md) |
| 4.5.10 | [Homogeneous targets](verified/post-halfway/IUPrintedTheorem4510Stock.lean#L76), [Second clause](verified/post-halfway/IUPrintedArrowExtensionalScopeStock.lean#L14) | Both classification directions, the exact exceptional ordinal condition, and one Borel test fixed before the target. [Verification](verified/reports/chapter-4-5-original/README.md) |
| 4.8.1 | [High sources](preserved-codex/481/source/IU481HighSources.lean#L93-L122) | One countable threshold, independent of the ladder system, above which every countable positive ω-power source is prime to the given Borel target and outside the prescribed potential Π rank. [Verification](preserved-codex/481/README.md) |
| 4.5.7 | [First two jumps](preserved-codex/457/src/IUPrintedTwoJump457.lean) | Binary first-two-jump criterion and the arbitrary classifiable-host countable/simultaneous versions. [Evidence](preserved-codex/457/README.md) |
| 4.6.2 | [Meager-spectrum products](preserved-codex/4623/src/IUForestProduct462.lean) | Exact product with a nonempty countable family of jumps, including rank zero. [Evidence](preserved-codex/4623/README.md) |
| 4.6.3 | [Conditional bounds](preserved-codex/4623/src/IUForestBounds463.lean) | Exact supported coordinate bounds and simultaneous Borel attainment at the printed hypotheses. [Evidence](preserved-codex/4623/README.md) |
| 5.1.1 | [Replacing classes](preserved-codex/511/src/ReplacingClasses.lean) | Borel class replacement, exact multiset readback, and single and simultaneous jump reductions. [Evidence](preserved-codex/511/README.md) |
| 9.4.1 | [Marked rosters](preserved-codex/941/src/IU941.lean) | All five marked-ideal classification, product and orbit clauses. [Evidence](preserved-codex/941/README.md) |
| 9.8.1 | [Simultaneous largeness](preserved-codex/981/src/IUPrintedSimultaneousLargeness981.lean) | Exact Σ¹₂-completeness for strict choice with globally Gδ double-large sections. [Evidence](preserved-codex/981/README.md) |
| 15.12.7 | [One Horn law](preserved-pro/15127/src/IUPrinted15127ExactOneHornD8AllClausesFromOriginalModelData.lean) | D₈, the order-32 countermodel, and exact attained internal host number ℵ₃ in the indicated model. [Evidence](preserved-pro/15127/README.md) |
| 6.3.4 | [Simultaneous thinning](preserved-codex/634/src/IU634SimultaneousThinning.lean) | One continuous rowwise reduction for all prescribed marked or unmarked charts, including the individual reductions. [Verification notes](preserved-codex/634/README.md) |
| 9.4.16 | [Lean source](preserved-pro/9416/src/Printed.lean) | Fixed countable bases: the original smooth whole-fiber counterexample at the stated scope. [Package notes](preserved-pro/9416/README.md) |
| 11.4.3 | [Lean source](preserved-pro/1143/src/IU1143ChangingTheBasePrintedFullOriginal.lean) | Changing the base: the same nominal law and one readout isometry for all Borel cuts. [Package notes](preserved-pro/1143/README.md) |
| 11.8.3 | [Atomless boundaries](preserved-pro/1183/src/IU1183AtomlessBoundaries.lean) | Norm and Banach weak Hilbert classification, every infinite dimension, and the exact weak-star, pasting and total-variation characterization. [Verification notes](preserved-pro/1183/README.md) |
| 15.8.1 | [Lean source](preserved-pro/1581/src/IU1581BothArmsExactNumberFinal.lean) | The two last-layer group universality results, for the actual free nilpotent groups and path groups. [Package notes](preserved-pro/1581/README.md) |
| 15.10.1 | [Cubic test](preserved-codex/15101/IUPrintedCubicTest15101.lean#L65-L72) | Arbitrary field and finite-dimensional class-at-most-three Lie algebra: the exact cubic tensor criterion is equivalent to embedding into a central extension of a graph Lie algebra, and the forward construction gives a finite-dimensional extension. [Verification](preserved-codex/15101/README.md) |
| 15.10.2 | [Block deletion](preserved-pro/15102/src/IU15102Printed.lean) | Exact numerical and Borel block-deletion universality for groups, Lie algebras, and associative algebras, for internal and arbitrary hosts. [Verification notes](preserved-pro/15102/README.md) |
| 15.10.3 | [Exact width](preserved-pro/15103/src/IU15103Printed.lean) | Exact width at all infinite cardinals: Lie, associative, and exponent-p group witnesses, including arbitrary eligible host lower bounds. [Verification notes](preserved-pro/15103/README.md) |
| 9.9.1 | [Scalar and structural matches](preserved-codex/991/src/IUPrintedScalarStructural991.lean) | The three criteria are equivalent for the same coupling, and its compact Markov operator implies all three. [Verification notes](preserved-codex/991/README.md) |
| 16.2.6 | [Borel multilinear operations](preserved-codex/1626/src/CycleTheorem.lean) | Exact Kunen criterion for higher arity and unconditional unary/empty case, with repeated and cyclic sorts. [Verification notes](preserved-codex/1626/README.md) |
| 16.4.4 | [Regressive operations](preserved-codex/1644/src/RegressiveOperations.lean) | Countable universality for regressive guests without full universality, and the same-operation distinction at the stated regular uncountable cardinals. [Verification notes](preserved-codex/1644/README.md) |

| 15.6.1 | [Boundary at three](preserved-codex/15613/src/IU156Boundary.lean) | The five original equation-class cases, with internal versus arbitrary reduct hosts and exactness under the printed cardinal equality. [Verification notes](preserved-codex/15613/README.md) |
| 15.6.3 | [Sharp small-class refinements](preserved-codex/15613/src/IU156Small.lean) | Exact class-three group size and exponents in every printed refinement, including the uniquely divisible torsion-free case. [Verification notes](preserved-codex/15613/README.md) |
| 15.7.1 (`uni:mbo:olive`) | [Interval identity test](preserved-codex/1571/src/IU157IdentityTest.lean#L49-L74) | All three equivalences for each of the five original equational class types, with every intermediate host class. The finite converse does not assume a forcing construction. [Verification](preserved-codex/1571/README.md) |
| 15.7.2 | [Model companions and interval obstructions](preserved-codex/1572/src/IU157ModelCompanion.lean#L45-L64) | Exact mixed-bound ordinary/elementary equality, both threshold-law alternatives, and completeness for model companions of all five original classes. [Verification](preserved-codex/1572/README.md) |
| 18.5.1 | [Countable separation](preserved-codex/1851/src/IU1851PrintedCountableSeparation.lean) | Countable Fréchet separation, the exact cover minimum and the improper case; the three analytic finiteness conditions. [Verification notes](preserved-codex/1851/README.md) |

| 13.3.1 | [Continuous tests](preserved-codex/1331/src/IU1331ContinuousTests.lean) | Five equivalent original conditions, with arbitrary compatible product metric, continuous test families and the separate signed dual-value identity. [Verification notes](preserved-codex/1331/README.md) |

| 7.4.2 | [Sharp simultaneous optimization](preserved-codex/742/src/IUPrintedSharpCommonLaw742ArbitraryPresentations.lean) | Exact threshold and cut-vector obstruction for separate and shared observations, including both source and copy transport to arbitrary Borel-bireducible presentations. [Verification notes](preserved-codex/742/README.md) |

| 18.5.2 | [Coanalytic ideals](preserved-codex/1852/src/IU1852PrintedCoanalyticIdeals.lean) | Exact trichotomy for the same minimum cover number, with eventual-domination size precisely in the non-Borel case. [Verification notes](preserved-codex/1852/README.md) |

| 5.1.2 | [The type test](preserved-codex/512/src/Corollary512.lean) | The original sufficient jump-reduction test at every positive countable height, and the consequence for a passing complete extension. [Verification notes](preserved-codex/512/README.md) |

| 16.3.1 | [Exact transfer](preserved-codex/1631/src/ExactTransfer1631.lean#L101) | Original fixed W-name Boolean transfer, exact list and family numbers, noncollapse, and the density and ccc criteria. [Verification](preserved-codex/1631/README.md) |
| 16.3.2 | [Elementary reflection](preserved-codex/1632/names/src/RawNamedExtension.lean) | Original Boolean-valued reflection in the fixed W-name semantics, with actual named graphs and both list bounds. [Scope and verification](preserved-codex/1632/README.md) |
| 16.3.3 | [Realization by an Fσ test](preserved-codex/1633/src/UniFSigma1633.lean#L16-L42) | Exact ground-one iff a ccc extension of density at most κ and continuum κ with one named universal Fσ test; arbitrary named binary reverse, in the original Boolean W-name semantics. [Verification](preserved-codex/1633/README.md) |
| 16.3.5 | [The locked-row block](preserved-codex/1635/IU1635Complete.lean#L11-L18) | Exact preparation and both continuations under the printed cardinal hypotheses. The original marked-pair amalgamation is proved for the signed universal-graph continuation in native Boolean-name semantics. [Verification](preserved-codex/1635/README.md) |
| 16.3.7 | [Omitting a supporting coordinate](preserved-codex/1637-named/src/IU1637NamedOmitted.lean#L58-L81) | Exact original lower bound and Cohen application for arbitrary set-coded W-name host families, with checked matrix normalization, coverage transport, and retention. [Verification](preserved-codex/1637-named/README.md) |
| 16.3.8 | [Cohen spectrum](preserved-codex/1638/source/Cohen1638.lean#L18-L54) | Both original exact minima, attainment in the actual Cohen regular-open order, and arbitrary W-name families, for each finite arity and the printed ground bounds. [Verification](preserved-codex/1638/README.md) |

| 15.12.3 | [Mixed profile host numbers](preserved-codex/15123/src/IUPrinted15123ActualMixedProfileOrdinaryAndElementaryHostNumbers.lean) | Both attained ordinary and elementary host minima, via maximal profiles and the actual mixed companion, at the original independent cardinal bounds. [Scope and verification](preserved-codex/15123/README.md) |

| 15.12.4 | [Atomic test](preserved-codex/15124/src/IUPrinted15124AtomicTest.lean) | Both complete theories, the abelian stability and common atomic-IP alternatives, and both attained elementary host minima at independent bounds. [Scope and verification](preserved-codex/15124/README.md) |
| 15.12.5 | [Whole equational variety](preserved-codex/15125/src/IUPrinted15125ActualWholeEquationalVariety.lean#L40-L71) | Exact attained maximal-profile minimum from residual smallness, including the trivial correction and common-zero dichotomy. [Verification](preserved-codex/15125/README.md) |
| 15.12.6 | [All-residually-finite group varieties](preserved-codex/15126/new/IUPrinted15126Main.lean#L44-L61) | Exact attained ordinary minimum for every all-residually-finite variety, and the finite-group Sylow criterion. [Verification](preserved-codex/15126/README.md) |

| 18.7.3 | [Common answers with homogeneous pairs](preserved-codex/1873/src/IUEndModel1873PrintedTests.lean), [model application](preserved-codex/1873/src/IUEndModel1873Models.lean) | Both directions, one ordered-pair copy for all four requirements, and the original application to countable models at the stipulated upper bound. [Scope and verification](preserved-codex/1873/README.md) |

| 7.4.3 | [Two prescribed diffuse marginals](preserved-codex/743/src/IU743TwoPrescribedDiffuseMarginals.lean), [Haar thresholds](preserved-codex/743/src/IUPrintedDiffuse743HaarThreshold.lean) | Both sharp Haar thresholds and the common conull and comeager optimal-law conclusions on the actual recursive prime stage, with a continuous copy in the conull set. [Scope and verification](preserved-codex/743/README.md) |

| 10.5.2 | [Observable cuts](verified/post-halfway/IUObservableCuts1052Stock.lean#L326) | Pointwise reflection iff the exact attained Borel-upset formula holds for every pair of probability marginals; the coupling infimum is attained at finite repair depth. Existing proof; [named dependency order](verified/post-halfway-named-history-order.tsv). |

| 18.6.1 | [Mixed section hypotheses](preserved-codex/1861/src/IU1861MixedSectionHypotheses.lean) | One continuous injective copy for all four local requirements and invariant pieces, with both final pullback cubes on the same composite. [Scope and verification](preserved-codex/1861/README.md) |

| 11.9.8 | [Dales–Plebanek Problem 4.5](preserved-codex/1198/src/IU1198DalesPlebanek.lean) | The printed existential compactum and both exact Maharam multiplicities on one square, under the stated cardinal assumptions. [Scope and verification](preserved-codex/1198/README.md) |

| 2.4.1 | [Countable powers and class complexity](preserved-codex/241/src/PowerMain.lean#L87) | Both directions of the relative primeness theorem for countable powers and the original pointwise class-tail argument. [Scope and verification](preserved-codex/241/README.md) |

| 2.5.3 | [Constant or injective](preserved-codex/253/src/ConstantOrInjective.lean) | The original one-column and countable-column conclusions on the exact range of one continuous injective self-reduction. [Scope and verification](preserved-codex/253/README.md) |
| 18.5.3 | [Classification of orthogonal pairs](preserved-codex/1853/src/IU1853SampledTerminal.lean) | All three equivalent conditions on the original ideal and its polar, with the finite-arity sampled matrix argument discharging the needed implication. [Scope and verification](preserved-codex/1853/README.md) |

| 2.4.2 | [Products of orbit relations](preserved-codex/242/src/OrbitMain.lean) | Sufficiency for the actual dependent product, necessity for equality, and factor necessity under the stated class bound. [Scope and verification](preserved-codex/242/README.md) |

| 9.1.1 | [Invariant compact decomposition](preserved-codex/911/src/IU911.lean#L97) | Full classifiable-relation theorem, separating fields and four-way equivalence, including the original asymptotic and c₀ tests. [Scope and verification](preserved-codex/911/README.md) |
| 8.4.7 | [Countability is essential for tests on representatives](preserved-codex/847/src/PrintedCountabilityEssential847.lean) | The constant quotient has a represented point mass, yet the diagonal test hits its sole class for every tape at the exact open-level budgets. [Isolated proof and verification](preserved-codex/847/README.md) |

| 2.3.1 | [Exact range of resampling](preserved-codex/231/src/IU231ExactRange.lean) | All seven original category, probability, version, realization and ideal-criterion fields at the exact printed scope. [Scope and verification](preserved-codex/231/README.md) |
| 2.3.2 (`ls:thm:singlerows`) | [A test by single rows](preserved-codex/232/src/IU232ActualBorelMasks.lean#L114), [exact ideal](preserved-codex/232/src/IU232ActualBorelMasks.lean#L134) | For a Borel classifiable observation, every resampling mask is invisible exactly when each of its rows is individually invisible, in both the Haar and category readings and for either printed symmetry. [Sources and verification](preserved-codex/232/README.md) |
| A.1.2 | [Borel partitions from a hyperfinite exhaustion](preserved-codex/a12/src/GH/Profile.lean#L113) | One Borel profile and jointly Borel four-colour partitions of all sections at each positive radius, using the ambient graph distance. [Verification notes](preserved-codex/a12/README.md) |
| A.3.1 (`new:app:cofinite`) | [Cofinite minor chain](preserved-codex/a31/Chain.lean#L54-L72) | Strictly increasing modulo minor twins, with infinite countable cofinite graphs of maximum degree at most three. [Verification notes](preserved-codex/a31/README.md) |

## Gregory downstream corollaries

| Printed claim | Lean endpoint | Scope |
| --- | --- | --- |
| 3.4.3 | [GregoryClique](preserved-pro/chapter-3/src/GregoryClique.lean) | The clique case on real infinite-clique enumerations, allowing repetitions. |
| 3.4.4 | [ChangingHost](preserved-pro/chapter-3/src/ChangingHost.lean) | Both changing-host implications, simultaneous ordered tests, and the single-color pinning obstruction. |
| 3.5.1 | [PinsBound351](preserved-codex/pins351/src/PinsBound351.lean) | Exact support-bound equivalence for both homogeneous colors, the ground-pinning equivalence, and every witnessing Borel reduction. [Scope and verification](preserved-codex/pins351/README.md) |
| 3.5.2 | [PinsWeak352](preserved-codex/pins352/src/PinsWeak352.lean) | Exact virtual-class count, support and pinned cardinals of the unrestricted jump, and failure of weak compactness including every finite iterate from the second onward. [Scope and verification](preserved-codex/pins352/README.md) |
| 3.5.3 | [PinsArrows](preserved-pro/chapter-3/src/PinsArrows.lean) | Both jump equivalences, simultaneous homogeneity, and the unrestricted arbitrary-rank negative conclusions. |
| 3.5.4 | [Classifiable bases](preserved-codex/354/src/Classifiable354.lean) | The literal jump is weakly compact iff the classifiable quotient is countable; both original base and power arrows. [Verification notes](preserved-codex/354/README.md) |
| 3.5.5 | [Drop](preserved-codex/355/src/Drop.lean#L6-L18), [verification](preserved-codex/355/README.md) | A Borel relation with meager classes preserves its own degree on every comeager restriction, but its jump drops from J₂ to J₁ on an invariant comeager Borel set. |

See the [pinned dependencies and verification notes](preserved-pro/chapter-3/README.md).

## Eventual membership in ideals in arbitrary membership models

| Printed claim | Lean theorem | Scope |
| --- | --- | --- |
| 8.2.3 | [Eventual membership in ideals](preserved-codex/823/src/IU823Scope.lean#L12-L35) | Arbitrary internal Turing-ideal assignments with no invariance, in all membership models of the stated ZF axioms and internal AD, including nonstandard models. [Verification](preserved-codex/823/README.md). |

## Fixed and moving outputs

| Printed claim | Lean theorem | Scope |
| --- | --- | --- |
| 16.4.3 | [Fixed and moving outputs](preserved-codex/1643/src/IU1643Result.lean#L60-L78) | Singular radius obstruction, exact strong-limit ℵω decoder criterion and list size, both ZFC nonimplications on infinite carriers, and the transfer under κ^ω=κ. Full ZFC satisfaction and decoder interpretation of the separate Hechler extension are not asserted. [Verification](preserved-codex/1643/README.md). |

## Diagonal evaluation in arbitrary membership models

| Printed claim | Lean theorem | Scope |
| --- | --- | --- |
| 8.2.1 | [J821Final](preserved-codex/821/src/J821Final.lean), [verification](preserved-codex/821/README.md) | In arbitrary internal ZF+AD models, both conull and comeager Borel selection for each total internal relation on reals, with actual internal selector graphs and coded null and dense-open witnesses |
| 8.2.2 | [Diagonal evaluation](preserved-codex/822/IU822FairWhole.lean#L13-L30) | In arbitrary membership models of ZF and internal AD, the actual internal fair law, every prescribed internal Borel probability, and category give the three conclusions on one exact cone test H. [Verification](preserved-codex/822/README.md). |

### Further complete results

| Printed claim | Lean theorem | Scope |
| --- | --- | --- |
| 2.5.5 | [JumpConclusion](preserved-codex/255/src/JumpConclusion.lean), [verification](preserved-codex/255/README.md) | Sharp finite hit bounds, recurrent hits and common invariant choices, and primeness against products of countable sets of idealistic classes, for one column and countably many columns |
| 8.4.1 | [The missing mass](preserved-codex/841-internal/join/work/IU841MissingMass.lean#L13-L180), [verification](preserved-codex/841-internal/README.md) | In arbitrary internal ZF+AD models, the greatest represented sublaw, all four attained extrema, and one common maximizing fair-open test, cut and null exception for every absolutely continuous probability |
| 8.4.2 | [IURawComparisons842](preserved-codex/842-internal/IURawComparisons842.lean), [verification](preserved-codex/842-internal/README.md) | Both raw-comparison clauses, with greatest represented law and singular compact avoidance inside arbitrary first-order membership models of ZF+AD |
| 9.3.1 | [IU931Printed](preserved-codex/931/project/IU931Printed.lean), [verification](preserved-codex/931/README.md) | Both printed product and Borel orbit arms: K, all five equivalent conditions in each arm, and the hyperfinite bireduction |
| 10.8.1 | [IUAll1081](preserved-codex/1081/src/IUAll1081.lean), [verification](preserved-codex/1081/README.md) | Nonuniversality of equality of actual generic extensions, both countable transitive grounds and grounds with an externally countable internal forcing powerset; a fixed finite fragment of ZFC suffices |
| A.1.1 | [IUAppendixA11](preserved-codex/a11/src/IUAppendixA11.lean), [verification](preserved-codex/a11/README.md) | Full Σ¹₂-completeness, fixed degree-three hyperfinite-forest hardness, and reductions using induced copies of an arbitrary fixed locally finite hyperfinite forest of infinite Borel asymptotic dimension |
| A.1.3 | [`Weiss.nilpotent_by_cyclic_series`](weiss-A13/Lean/CyclicSeries.lean#L57), [verification and replay](weiss-A13/README.md) | Every Borel action of a countable nilpotent-by-polycyclic group has a hyperfinite orbit relation on the whole standard Borel space. No freeness or finite generation of the kernel is assumed. |
| 9.2.2 | [IU922](preserved-codex/922/src/IU922.lean), [verification](preserved-codex/922/README.md) | One fixed nonsmooth lightface Δ¹₁ equivalence and recursively closed invariant nonsmooth set, with an invariant effective selector constant there for each of the three printed alternatives |
| 9.2.4 | [IU924](preserved-codex/924/src/IU924.lean#L893-L898), [verification](preserved-codex/924/README.md) | The fixed original closed example has exactly the row relation's Borel degree; one embedding preserves all prime comparisons. All Borel coarsenings retain singleton classes outside the closed domain, admit effective invariant selection on qualifying fields, and preserve lightface complexity when applicable, including the input-varying alternatives for fixed uniformly hyperarithmetic law sequences |
| 6.3.2 | [Sums]( preserved-codex/632-model/src/IU632Result.lean#L63-L73), [verification](preserved-codex/632-model/README.md) | In arbitrary internal ZF+AD models, the full ordered-injective-arity witness criterion for `Q ⊔ κ` at κ≥Θ, exact factorial indexing for higher ordinal families, and the literal ternary 3/6/6 specialization |
| 6.3.3 | [Rectangles](preserved-codex/633/src/IU633Rectangles.lean), [full interval arm](preserved-codex/633/check/Crosswalk.lean) | Internal arbitrary-model AD proof of countably many full rectangles, a single rectangle at uncountable cofinality, and a common full section in every occupied bounded interval |
| 8.11.1 | [Cone content](preserved-codex/8111-whole-cone-content/src/I8111Result.lean#L37) | The actual cone law with both AD for arbitrary internal families and DC for Borel incidence with internally countable sections, and the same strict upper cut on one cone. [Exact verification](preserved-codex/8111-whole-cone-content/README.md). |
| 8.11.2 | [IU8112ContentOfDegree](preserved-codex/8112/src/IU8112ContentOfDegree.lean), [verification](preserved-codex/8112/README.md) | Exact content dichotomy for every degree at every oracle above the zero jump; in the positive case ordinary random representatives exist and all of them are relative Schnorr random |
| 8.4.3 | [Endpoint843](preserved-codex/843-internal/Endpoint843.lean#L99-L105), [verification](preserved-codex/843-internal/README.md) | In arbitrary internal ZF+AD models, on every subspace and continuous Baire-valued map, one internal eventual bound has a failure set with null quotient image under the original fair open-square no-hit hypothesis |
| 8.4.4 | [IU844PosPart](preserved-codex/844-internal/src/IU844PosPart.lean), [verification](preserved-codex/844-internal/README.md) | In arbitrary internal ZF+AD models with the fixed fair Cantor law, a countable-class quotient law vanishing on raw-zero sets has a nonzero dominated part with an internal Borel probability representative |
| 8.4.5 | [The zero–one case](preserved-codex/845-zero-one/src/IU845ZeroOne.lean#L76-L87), [verification](preserved-codex/845-zero-one/README.md) | In arbitrary internal ZF+AD membership models, each quotient ultrafilter is countably complete and gives a probability; representation is equivalent both to the printed fair-section commutation on every internal relation and to zero expected hit mass for every permitted test |
| 8.8.3 | [Global labeling of a pair](preserved-codex/883-global-labeling-of-a-pair/src/IU883GlobalLabel.lean#L50) | Actual total Borel pair graph in the original AD model, with distinct degrees, unordered Turing invariance, and no arbitrary internal Turing-invariant selector. [Exact verification](preserved-codex/883-global-labeling-of-a-pair/README.md). |
| 8.8.4 | [Essentially constant maps](preserved-codex/884-internal-whole/src/IU884Whole.lean), [verification](preserved-codex/884-internal-whole/README.md) | In arbitrary internal ZF+AD membership models, every map from a finite or countable translated degree product to the eventual-equality quotient is constant off a fair-product null set; the actual same-model Borel selector is proved, not assumed. |
| 8.9.2 | [Choosing small tests](preserved-codex/892-choosing-small-tests/src/IU892Printed.lean#L13-L24), [verification](preserved-codex/892-choosing-small-tests/README.md) | In arbitrary internal ZF+AD membership models, both original small-test arms for any ordered internally finite mixed category/measure word: a Borel null target, and a jointly Borel relation with null vertical sections everywhere under the stated countable-set avoidance. |
| 13.1.2 | [IUAnalyticJumps](transport/IUAnalyticJumps.lean#L104-L130), [verification](preserved-codex/1312/README.md) | A fixed answer for each analytic quota system on a single copy exists exactly when every joint Borel homomorphism has a full-degree fiber; the ordinal jump criterion uses the sharp bad-cut threshold and the printed nonreduction orientation |

| 9.2.1 | [IU921Printed](preserved-codex/921-whole/src/IU921Printed.lean) | Typical constant selection from the actual Borel invariant nonempty Kσ field: every Borel selector on the fair and residual products, separate common points and lightface hyperarithmetic refinements. [Exact original verification](preserved-codex/921-whole/README.md). |

| 2.3.3 | [IU233](preserved-codex/233-whole/src/IU233.lean) | Under either nondegenerate reading, no proper extension iff collapse or avoidance for arbitrary Borel targets, simultaneously for countably many tests, with only avoidance for reductions. [Exact original verification](preserved-codex/233-whole/README.md). |

| 10.7.5 | [IU1075Whole](preserved-codex/1075-whole/src/IU1075Whole.lean) | Actual cone countable-fiber equivalence for a Borel homomorphism and its projected stabilizers, and weak action universality in both directions for a countable quotient with amenable kernel. [Exact verification](preserved-codex/1075-whole/README.md). |
| 10.7.6 | [IU1075Identity](preserved-codex/1075-whole/src/IU1075Identity.lean) | A countable group is weakly action universal exactly when its actual subgroup conjugacy relation is weakly universal. [Exact verification](preserved-codex/1075-whole/README.md). |

| 2.2.1 | [IU221Whole](preserved-codex/221-arbitrary-whole/IU221Whole.lean) | A finite head and total retained-degree map in both the fair and category readings, on the original arbitrary ZF+AD model and actual internal countable arrays (including empty and nonstandard). [Exact original verification](preserved-codex/221-arbitrary-whole/README.md). |

| 3.1.1 | [Ordinary ZFC](preserved-codex/311-native-finite-symbols/src/IU311LiteralOrdinary.lean), [internal ZF+AD](preserved-codex/311-whole/src/IU311Whole.lean) | One actual Borel copy for the ordinal/list families, common Cantor omission, least finite supports and locality, and unary/Boolean-cell clauses in both printed interpretations. [Exact verification](preserved-codex/311-whole/README.md). |
| 6.4.1 | [IU641Whole](preserved-codex/641-whole/fresh/src/IU641Whole.lean) | Original arbitrary-model internal AD: fixed unordered ternary witnesses on both quotients, unary and binary Jónsson assertions and least arity three on the original combined quotient, and the ordered companion. [Exact verification](preserved-codex/641-whole/README.md). |

| 6.4.2 | [IU642Printed](preserved-codex/642-whole/marker642/src/IU642Printed.lean) | Actual harmonic quotient in the original arbitrary internal AD model: one unordered ternary witness on each full subset, and failures of both the three-argument and full Jónsson properties. [Exact verification](preserved-codex/642-whole/README.md). |

| 16.3.9 | [SignedThreeLevels1639](preserved-codex/1639-whole/src/SignedThreeLevels1639.lean) | One cardinal-preserving signed–Cohen extension with continuum ℵ₃ and both higher powers ℵ₄, and the exact 1/ℵ₃/ℵ₄ minima, attained and minimal for every named group variety in both host classes. Original Boolean W-name interpretation; [exact verification](preserved-codex/1639-whole/README.md). |

| 3.2.1 | [Ordinary ZFC](preserved-codex/321-ordinary-complete/IU321Ordinary.lean), [internal ZF+AD](preserved-codex/321-internal-complete/proof/adapt/src/CECanonical321.lean) | Both printed one-copy classifications: same tagged finite meet quotients and permitted isomorphisms, converse, intersection observables and finite fixed-arity rules. Ordinary Borel mixed equality includes distinct-argument domains, all finite arities and nullary maps. [Exact verification](preserved-codex/321-ordinary-complete/README.md). |

| 3.2.2 | [IU322Whole](preserved-codex/322-whole/IU322Whole.lean) | Fifteen rules for unordered pairs in both printed ZFC and arbitrary-model internal AD readings, with uniqueness, all realizations on the same copy, and noncollapse under every admissible injection. [Exact verification](preserved-codex/322-whole/README.md). |

| 3.2.3 | [Ordinary ZFC](preserved-codex/323-whole/ordinary/IU323Ordinary.lean), [internal ZF+AD](preserved-codex/323-whole/internal/src/IU323Classified.lean) | On the actual same copy, every finitary fiber is finite, Cantor-sized or X-sized, and none is countably infinite. Both ordered and unordered pullbacks and images. [Exact verification](preserved-codex/323-whole/README.md). |
| 3.3.2 | [Ordinary ZFC](preserved-codex/332-whole/ordinary/actual/CountOrdinary.lean), [internal ZF+AD](preserved-codex/332-whole/internal/IU332Whole.lean) | One fixed coloring on countably infinite unordered subsets realizes every real on every copy, Borel on enumerations in ZFC. The actual internal AD proof also postcomposes with all Cantor-surjections and supplies one onto X. [Exact verification](preserved-codex/332-whole/README.md). |

| 16.4.10 | [Fixed-cardinal consistency contrast](preserved-codex/16410-16411-whole-consistency/src/FixedCardinalComplete16410.lean#L11), [verification](preserved-codex/16410-16411-whole-consistency/README.md) | From model-theoretic Con(ZFC), an actual fixed-cardinal Cohen extension with the discrete omission and both the abstract and metrizable-SIN independence assertions. |
| 16.4.11 | [Beyond metrizable hosts](preserved-codex/16410-16411-whole-consistency/src/BeyondMetrizableComplete16411.lean#L38), [verification](preserved-codex/16410-16411-whole-consistency/README.md) | An actual discrete guest whose common central involution cannot be separated by the prescribed residual family, and both arbitrary Hausdorff SIN model witnesses at the fixed weight, on the same contrast. |
| 16.4.12 | [WholeSpectrum16412](preserved-codex/16412-whole/src/WholeSpectrum16412.lean) | Exact attained 1/K⁺ spectrum for every infinite λ≤K, for abstract and all prime-restricted guests with arbitrary hosts, on the actual same Cohen extension. [Exact verification](preserved-codex/16412-whole/README.md). |

| 2.3.4 | [IU234Whole](preserved-codex/234-whole/src/IU234Whole.lean) | Both original simultaneous separation readings and both directed harmonic primeness implications. [Exact verification](preserved-codex/234-whole/README.md). |
| 8.11.3 | [IU8113Whole](preserved-codex/8113-whole/next/src/IU8113Whole.lean#L73) | The actual four-way internal equivalence, with all degree events and moving rather than fixed oracles for the positive-closed and Schnorr tests. [Exact verification](preserved-codex/8113-whole/README.md). |
| 8.11.4 | [Borel tests for relative randomness](preserved-codex/8114-whole-relative-randomness-equivalence/src/YuEquivalence8114.lean#L21) | Under only the original model's DC, proves pairwise equivalence of Borel cone-law transfer, a degree-invariant Borel relative-random map, and Borel uniform selection for arbitrary countable Borel equivalence relations and positive Borel sections. The fixed original board is decided via the already checked same-model §8.11.1 transfer, not assumed. [Exact verification](preserved-codex/8114-whole-relative-randomness-equivalence/README.md). |

| 8.5.1 | [IU851Representation](preserved-codex/851-whole/src/IU851Representation.lean#L35) | Printed representation for arbitrary internal countable-fiber surjections, with actual completed indicator law and the canonical fair probability in the same AD model. [Exact verification](preserved-codex/851-whole/README.md). |

| 3.3.1 | [Ordinary ZFC](preserved-codex/331-whole/delta/IU331Ordinary.lean#L26), [internal ZF+AD](preserved-codex/331-whole/delta/IU331Universal.lean#L143) | Universal ordered and orbit colors in both printed readings, with realization on every original copy and simultaneous factorization on one further copy. [Exact verification](preserved-codex/331-whole/README.md). |

| 8.8.2 | [IU882CommonStrict](preserved-codex/882-whole/IU882-fair/src/IU882CommonStrict.lean#L11) | One actual strict upper bound simultaneously for Martin, every category translate and all finite and internally countable random products. [Exact verification](preserved-codex/882-whole/README.md). |

| 3.2.4 | [Ordinary ZFC](preserved-codex/324-whole/ordinary/ordinary/src/IU324Ordinary.lean#L282), [arbitrary-model ZF+AD](preserved-codex/324-whole/ad/ad/src/IU324Expanded.lean#L11) | Both printed sharp multiplicity readings, simultaneous upper and attained exact lower bounds, all six values, and the pair/triple versus quadruple contrast. [Original verification](preserved-codex/324-whole/README.md). |

| 6.2.1 | [Simultaneous choice and preservation of perfect restrictions](preserved-codex/621-622-whole/src/IUChapterSixJoins.lean#L15), [verification](preserved-codex/621-622-whole/README.md) | Under internal ZF+AD⁺, all five equivalent conditions, the common class-indexed well-orders, and an injection of Q into a single failed row. The same-structure §6.1.1 input is proved and all the required codes are constructed from the rows. |
| 6.2.2 | [A common omitted family](preserved-codex/621-622-whole/src/IUChapterSixJoins.lean#L45), [verification](preserved-codex/621-622-whole/README.md) | Under internal ordinary AD, disjoint Cantor witnesses simultaneously avoid both output modes on every tuple, including empty and repeated entries. The exact size conclusions on the same witnesses follow under AD⁺ and any of the five conditions. |
| 6.3.1 | [IU631AProducts](preserved-codex/631-whole/IU631AProducts.lean#L59) | Exact ordered iff and unordered positive direction in all printed ordinal cases, arbitrary original internal AD models and nonstandard arities; the ω witnesses are unconditional in that context. [Original verification](preserved-codex/631-whole/README.md). |

| 10.8.4 | [IU1084Final](preserved-codex/1084-whole/IU1084Final.lean#L683) | Reverse inclusion over one random ground, both printed equivalences on the full old domains, with the null-section and old-product inputs proved. [Exact verification](preserved-codex/1084-whole/README.md). |

| 8.4.6 | [One common obstructions test](preserved-codex/846-whole/IU846Whole/wave/IU846Whole.lean#L32) | Original given-space and canonical same-model readings, one shared test before both law/mixture choices, every-tape success and exact missing mass u+v. [Original verification](preserved-codex/846-whole/README.md). |

## Checked proof components (not complete numbered results)

These modules are published separately from the complete numbered results. They do not change the numbered coverage count. See the [verification and dependency summary](verified/components/README.md).
Earlier entries from this same table are in [Checked proof components history 01](Checked-components-history-01.md). They remain scoped and are not included in the numbered coverage count.

| Printed context | Lean source | Checked scope |
| --- | --- | --- |
| §17.9.6 | [Positive hosts, histories and extension list upper bounds](preserved-codex/1796-histories-and-upper-bounds/src/JointBounds1796.lean), [verification](preserved-codex/1796-histories-and-upper-bounds/README.md) | From the original model-existence consistency premise, constructs positive internal group, variety and real Banach hosts and an actual same-cardinal Cohen extension with all the corresponding list upper bounds. No negative lower bounds, equality of list sizes or independence claim. |
| §11.12.1 | [Planar codes and restricted random subproducts](preserved-codex/11121-projected-planar-subproducts/src/IU11121ProjectedGround.lean#L34), [verification](preserved-codex/11121-projected-planar-subproducts/README.md) | Actual internally countable code supports, restricted generics, pointwise evaluation on enlarged support and disjoint-support ground independence. No arbitrary Borel section law on code-only supports, or three-model realization spectra. |
| §11.12.1 | [Fresh projection avoidance and blocking](preserved-codex/11121-fresh-projection-estimates/src/IU11121FreshProjected.lean#L51), [verification](preserved-codex/11121-fresh-projection-estimates/README.md) | Checked estimates on actual random extensions over the same internal ground, conditional on restriction and event-code data, cut arithmetic, finite-subunion bounds and projection-independence; blocking also needs the strict local density gap. No omitted-coordinate conversion or three-model realization-spectra proof. |
| §4.10.2 | [All-height band matching](preserved-codex/4102-physical-band-matching/current/src/IU4102MatchAllHeights.lean#L26), [verification](preserved-codex/4102-physical-band-matching/README.md) | Actual model-coded finite windows, typed charts, observer tests and all-height band matching. The arbitrary adjacent test service, PairRecoding and Simultaneous remain open; CutPullback and global bounds are conditional. |
| §13.B.1 | [Small extension preservation](preserved-codex/13b1-critical-names-projection/current/src/IU13BWExtension.lean#L51), [verification](preserved-codex/13b1-critical-names-projection/README.md) | On the original small presented order and generic, the original Woodin image is inaccessible with atomic agreement, and a higher measurable is preserved. Full elementary agreement, final proper iteration and the relative consistency result remain open. |
| §13.B.1 | [Woodin preservation and internal games](preserved-codex/13b1-woodin-internal-games/src/IU13BLWoodin.lean#L16), [verification](preserved-codex/13b1-woodin-internal-games/README.md) | In the original small presented forcing extension, Woodin survives at the same ordinal for arbitrary extension predicates and heights, and the higher measurable survives. Internal rank and game components are checked, but a common iteration, the remaining game transfer and final relative consistency remain open. |
| §16.3.6 | [Named unrestricted binary tensor cover](preserved-codex/1636-integral-universal-tensors/src/IU1636Integral.lean#L53), [verification](preserved-codex/1636-integral-universal-tensors/README.md) | The same named successive product supports a singleton unrestricted binary tensor cover at every condition, named minimum one, and eventual universality on the original binary towers. No ordinary-extension interpretation or standard Borel variety claim. |
| §16.4.10, §16.4.11 | [Actual constructible GCH supplier](preserved-codex/16410-constructible-gch-supplier/README.md) | From actual model existence, constructs an original internal model of GCH using the proved constructible order and collapse-height producers. Shared input for §§16.4.10–11; no isometric host or numbered whole. |
| §11.12.1 | [Actual planar random pairs and ground tests](preserved-codex/11121-planar-random-pairs/README.md) | On the supplied consistency premise, constructs actual original random pairs over the ground, independence and partial injectivity, old null and positive test comparison, and pointwise recurrent rational-ray rectangles. No arbitrary extension-coded Borel/Sections/Fubini, three models or whole. |
| §17.9.4 | [Hereditary domains and face spaces](preserved-codex/1794-hereditary-domain/README.md) | Actual hereditary domains and face spaces with the original paired partial partitions and power calculations on the same Cohen presentations. No SetInitial at K or Q, no global completion or numbered credit. |
| §4.10.2 | [Post-copy finite windows](preserved-codex/4102-checked-post-copy-windows/README.md) | Actual protected observer passages and two-sided post-copy windows with passing approximation at each precision. Not full adjacent matching, ReachesThree, Simultaneous, or whole; original retained projection strict exit absent. |
| §8.10.1 | [Actual internal probability arm](preserved-codex/8101-internal-probability-arm/README.md) | For the original arbitrary internal AD CBER chart with supplied row probabilities, constructs the unique product law, proves both null-cover/detection directions, and supplies every admissible-head conclusion for completed quotient events. Probability arm only, not the explicit joint numbered endpoint. |
| §17.7.2 | [First signed source decisions and upper contact](preserved-codex/1772-first-signed-source-decisions/README.md) | Proves actual arbitrary internally short signed source decisions and upper contact at the first original signed successor, with the original product, old target and literal same-ground conditions. No t-regularity, upper subclub coverage, station/name/body, Display or whole. |
| §13.B.3 | [Bounded relative cut and marked interpretation](preserved-codex/13b3-bounded-relative-cut-template/README.md) | Actual bounded-cut structure, quotient/collapse and term theory with marked interpretation and arbitrary-set linked graph on the fixed supplied original selector and cuts. No arbitrary accepted-candidate validation, full internal sharp or whole. |
| §8.2.4 | [Internal degree and random transfer](preserved-codex/824-internal-degree-random-transfer/README.md) | Actual absolute degree intersections, ranked cone transfers, internal fair-coin Boolean/quotient evaluation and reading of supplied names. No construction of the needed winning-strategy name, analytic positive selection, or either numbered clause. |
| §16.4.10 | [First condensation checkpoint](preserved-codex/16410-first-condensation-checkpoint/README.md) | Actual same-model bounded Skolem hull, truth via elementarity, collapse/fixation, and internally bounded ordinal trace. This is not identification of the collapsed object with an L level, the GCH proof, or numbered credit. |
| §16.3.4 | [Actual internal orders and ordinary readings](preserved-codex/1634-internal-orders-and-readings/README.md) | Same internal M2/M3 orders, literal generic readings, F-sigma candidate and exact first arithmetic reduction. No cardinal preservation, three outcomes, universality or whole. |
| §10.7.7 | [Hyperbolic seed and exact group obstructions](preserved-codex/1077-caprace-hyperbolic-seed-group-obstructions/README.md) | Proves four-point hyperbolicity, nondegeneracy and ICC for the actual original Caprace seed. The exact quotient filling and graded alternatives retain their explicit obstruction; neither group-existence assertion nor the whole printed theorem is proved. |
| §8.11.4 | [Same-model DC Borel transport](preserved-codex/8114-dc-borel-transport/README.md) | Under same-model DC proves (Y iff U) and (Y implies B), with actual Borel chart transport, internal code and test rosters, and a concrete fixed board. The reverse B implies Y requires Decided or an actual supplied native winner on that board and is not proved. No AD or whole credit. |
| Appendix A.2.1 | [Variable hierarchy and encoder obstruction](preserved-codex/a21-variable-hierarchy-obstruction/README.md) | Actual all-stage tree birth, adjacent counts, odd quotient actions and smooth area-preserving family, plus distinct outside-orbit words with small f-bar for this specific encoder. No Proposition 63 separation, measure-conjugacy or whole. |
| Appendix A.2.1 | [Checked radix and signed jitter bounds](preserved-codex/a21-checked-radix-jitter/README.md) | Exact mixed-radix digit separation and recovery, the even-base signed close-pair recovery, and a finite hit bound under the stated separation conditions. No arbitrary displacement theorem, conjugacy classification or whole. |
| §11.12.2 | [Signed regularity and budget reduction](preserved-codex/11122-signed-budget-reduction/README.md) | Actual signed probability regularity, length-null-to-null-hull comparison, bounded closed Lusin approximation, and a charged-cover dichotomy for supplied named covers on the same model. No reverse hull-to-length-null theorem, ground agreement conversion, forcing-level prefix charges or whole. |
| §8.8.1 | [Actual observation comparison and energy](preserved-codex/881-observation-comparison/README.md) | Proves exact same-model mark integrals, conditional convergence, binary Bayes and energy, and carry-adjusted binary coordinate translations. No all-branch width-two/four shear or noFailureCode, and no whole credit. |
| §13.B.4 | [Moving truth and extension schemas](preserved-codex/13b4-moving-extension-schemas/README.md) | Actual moving first-order truth on the original decoded cuts, same-order/same-generic forcing transfer, and elementwise extension separation, replacement and Def successor steps under supplied guards. The earlier exact ClubTheory prerequisite is supplied. No stage-carrier membership theorem for the successor, arbitrary sharps, or whole. |
| §13.B.2 | [Cross collapse, master and reading receivers](preserved-codex/13b2-cross-collapse-master-read/README.md) | Actual hereditary evaluations agree across the supplied collapses; conditional compatible-slice master and limit reading are checked on the original internal orders. No producer of CrossCandidate.Copy or same-candidate PacketReflection, no global proper iteration or whole. |
| §4.10.1 | [Conditional fusion and explicit comparison defects](preserved-codex/4101-conditional-fusion-witness/README.md) | Builds the original-basis Borel graph into Core with the actual aligned batch and supplied local extension. Makes failures at any cut explicit and settles rank-zero-only comparison; no actual unrestricted local producer, full RangeInto or threshold/whole. |
| §4.10.2 | [Higher incidence on labelled split-row sections](preserved-codex/4102-checked-higher-incidence/README.md) | Actual fixed-diagram higher incidence and ReachesThree for the stipulated independently labelled split-row sections. No full-chart ReachesThree, Simultaneous or whole; one retained old strict receipt remains absent. |
| §8.7.4 | [Isolated permutation and join calculation](preserved-codex/874-isolated-permutation-join/README.md) | Original-model ordered quotient reduction, finite residual and product-fiber calculations, and fresh-event obstruction under explicit MachineLaws and CodesRed. No earlier unavailable native arm, complete printed implication, or whole credit. |
| §17.9.5 | [Actual ordinary bank obstruction](preserved-codex/1795-ordinary-bank-obstruction/README.md) | Constructs the actual same-model ordinary bank, prime coefficient operations, row sums and both original forcing alternatives. Does not establish the required metric/completion argument or the whole numbered result. |
| §6.2.2 | [Conditional common omitted family](preserved-codex/622-conditional-common-omission/README.md) | Proves the original common omitted-family conclusion under the literal same-model `HCProvider` premise. The ordinary internal AD omission and size cases (iii)–(v) are included; the (i)–(ii) size clauses still depend on the §6.1.1 forward input. No unconditional numbered credit. |
| §16.3.6 | [Actual successive mixed towers](preserved-codex/1636-successive-mixed-towers/README.md) | Proves actual same-product relative density and ccc, supported code and guessing steps, mixed tensor/group tower, family-dependent absorption for the stated guest bound, and the original 1-or-ℵ₃ dichotomy. No unrestricted-binary short universal cover, external realization, standard Borel or complete numbered conclusion. |
| §13.B.1 | [Outer absoluteness and one-step master](preserved-codex/13b1-outer-one-step-master/README.md) | Proves actual same-tree path and well-foundedness absoluteness, wide predensity, the one-step master construction, generic restriction and continuous reading for the supplied transitive-set semantics. No arbitrary ZFCModel adapter, countable-support iteration, consistency conclusion or full printed result. |
| §8.10.1 | [Actual internal category arm](preserved-codex/8101-internal-category-arm/README.md) | Proves both category covering directions and agreement on every original head in the actual arbitrary internal AD CBER chart. This is the category arm only; the probability arm and complete numbered result are not established. |
| §8.6.2 | [Strict-predecessor conditional client](preserved-codex/862-strict-predecessor-conditional-client/README.md) | Constructs the arbitrary law from commutation, and gives the full strict-predecessor representation, escape elimination and printed absorption conditionally on the original same-model AD and no-failure-code premise. The unconditional numbered result is not proved. |
| §11.12.2 | [Actual Borel agreement and cover reduction](preserved-codex/11122-agreement-cover-reduction/README.md) | Proves the actual probability-relative Borel agreement with an original total graph and condition truth, including the empty case, and a same-product positive ground hull with full parameter sections under the supplied coded cover. Includes the signed rational-ray law. No null-hull or outer equivalence, cover-cost/Fubini closure, Lusin conclusion or whole theorem. |
| §6.1.1 | [Local generic chains and tagged OD obstruction](preserved-codex/611-hjorth-local-genericity-and-od/README.md) | Proves the actual internal local generic chains and distinct branch limits for the specified restricted product, plus tagged OD obstruction and same-model pointwise and language progress. E0 fusion into `Reduction`, elimination of omission, `HCForward`, and the complete numbered equivalence remain open. |
| §2.2.2 | [Internal support-or-residue obstruction](preserved-codex/222-internal-support-or-residue/README.md) | In the original internal model, proves the strengthened `IU222FO.Decode.support_or_residue` obstruction and conditional signed two-root readout. The scoped alternative and conditional tables do not give FiniteSlices or the complete printed result. |
| §17.7.2 | [First signed source boundary](preserved-codex/1772-first-signed-source-boundary/README.md) | Proves the source boundary at the first original signed successor: the same-site product, actual source-domain and trimmed-row names, exact small intersections and old-target readback, and the two stated coverage obstructions. No source totality, stationarity, simultaneous guest construction, Display or complete numbered theorem. |
| §8.9.1 | [Conditional ordered matching assembly](preserved-codex/891-ordered-conditional-assembly/README.md) | Assembles the literal ordered matching alternatives and proves `ordered_matching_of_no_failureCode` for the original model under the explicit no-failure-code premise. The realized obstruction retains its original `Realizes` and ordered section law hypotheses. No unconditional §8.9.1 or §8.8.1 failure-code exclusion. |
| §10.7.7 | [Actual crossed-wire first-return scan](preserved-codex/1077-caprace-block-scan-first-return/README.md) | Proves the least positive return for the actual bounded block scan, with exact face and exterior itinerary and original crossed-survivor boundary paths. The root remains separate. No general converse, root weld, topology, CAT geometry, or full theorem. |
| §8.11.1 | [Actual fixed-announcement finite phase switch](preserved-codex/8111-zero-finite-phase-switch/README.md) | Constructs the actual model-coded strategy and finite phase switch for one fixed matched announcement. Does not give compatibility across announcements, a global or infinite switch, a complete cover, or the whole theorem. |
| §8.8.1 | [Actual weighted flip posterior](preserved-codex/881-observation-flip-posterior/README.md) | For each original internal index, constructs the actual conull live pair, least index, Borel partition and weighted normalized flip posterior with zero fallback, and proves the exact weighted identity in the same native measure and event kernel. No unweighted transport, energy, arbitrary transform, or full result. |
| §13.B.3 | [Actual relative same-point Skolem cuts](preserved-codex/13b3-relative-same-point-skolem/README.md) | Constructs the actual decoded-predicate Skolem expansion and retyped witness bank for the same original earlier points and elementary cuts. Proves the original bound for an ordinal-valued term supported strictly before the point. No internal truth, remarkability, all-height hulls, forcing, sharp transfer, or complete theorem. |
| §4.10.1 | [Actual ancestor-ordered Core request sequence](preserved-codex/4101-core-request-sequence/README.md) | Builds the complete internally finite ancestor-ordered target schedule of the original signed guard. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Exact addressed child matching append](preserved-codex/4101-addressed-fresh-match/README.md) | Proves the actual earlier-parent source word readback and a closed append for each genuine fresh child under that same original parent. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual limit-coordinate match certificate](preserved-codex/4101-limit-coordinate-match/README.md) | Converts the original matched limit endpoint and rung into the exact guarded numeric test certificate for the original coordinate. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual fresh canonical limit slot](preserved-codex/4101-limit-fresh-slot/README.md) | Obtains a genuine unused physical source and exact matching append for a canonical limit branch clearing the original old scalar bound. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual fresh positive-limit matching step](preserved-codex/4101-core-new-limit/README.md) | Constructs an actual canonical fresh limit candidate and closed append from the original lower endpoint, paired actual rung and prescribed upper record. Does not discharge all new request cases. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual mixed addressed successor match](preserved-codex/4101-core-new-addressed/README.md) | Constructs a fresh original addressed mixed successor with the same literal earlier parent, and appends it to the closed matching under the actual supplied lower and upper separation. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual roster from original signed demands](preserved-codex/4101-signed-demand-roster/README.md) | Decodes each genuinely usable original signed guard to the true primary physical slot and actual adjacent lower or path-rung demand; proves all extracted demands are active. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual new bottom demand in the aligned Core pool](preserved-codex/4101-core-new-bottom/README.md) | Places a genuine new nonreserved bottom request at a fresh canonical source in the exact aligned pool, satisfying the requested finite cylinder and upper tests while preserving the actual closed matching. Does not cover other new-slot kinds. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Literal decoder for original guard coordinates](preserved-codex/4101-demand-coordinates/README.md) | Decodes a true original guard-coordinate name to the actual internally finite rank, slot, index and value tuple, with exact original readback. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual placement in the aligned bottom pool](preserved-codex/4101-aligned-bottom-placement/README.md) | On the original aligned physical pool and the same fixed lookup, realizes an arbitrary new bottom cylinder with a nonreserved record and the required finite upper bits. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual unused canonical bottom slot](preserved-codex/4101-aligned-bottom-fresh/README.md) | Bounds all prior pool labels and uses the resulting literal canonical readback to prove an unused physical source slot, not merely an unused numerical label. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Closed append at an unaddressed rank](preserved-codex/4101-free-fresh-match/README.md) | Extends the actual closed matching between genuine unused source and target slots at an original unaddressed rank, without assuming a current image or a future action. No arbitrary-Core reduction or whole credit. |
| §11.12.2 | [Actual guarded rational-ray extension](preserved-codex/11122-guarded-ray-extension/README.md) | For a supplied typed ground map and the original recipe and extension guards, constructs the actual fresh extension signed-row evaluator with zero fallback and verifies equality at every old point. Includes the fair specialization. No named-function composition, new-point continuity, preservation or whole theorem. |
| §4.10.1 | [Actual ancestor-first request closure](preserved-codex/4101-sorted-demand-closure/README.md) | Constructs the literal internally finite ancestor closure of each supplied valid target request word, sorted so every proper ancestor occurs earlier. It does not assume the requests are matched. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Continuations in one fully pinned Core window](preserved-codex/4101-pinned-core-continuations/README.md) | Chooses one genuine next Core window with every whole old bottom payload fixed. After that choice any internally finite old-path lengths can be realized simultaneously, preserving the original match. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Typed original guard tests and static failures](preserved-codex/4101-typed-guard-tests/README.md) | Gives the actual usable raw-coordinate guard or an exact static negative on the original raw carrier. The valid case still needs genuine matching witnesses. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Entire original bottom payload pins](preserved-codex/4101-original-bottom-pins/README.md) | Constructs the exact internally finite original mark and payload array from the closed canonical matching. Proves true pool membership, injectivity and preservation of every whole old marked bottom value. The original handwritten parent table and the independently resolved correction are both retained; see [PUBLISHED-OBJECT-TIES.tsv](PUBLISHED-OBJECT-TIES.tsv). No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Core split trial with entire bottom payloads pinned](preserved-codex/4101-pinned-split-trial/README.md) | Chooses an actual signed Core window on the original carrier with the prototype preserving every whole old bottom value, both old path-prefix profiles, and all given old signed tests. Does not claim a total placement of new demands. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Closure of the actual demand ancestor line](preserved-codex/4101-all-demand-ancestors/README.md) | Verifies transitivity of physical ancestry and closes the entire genuine finite ancestor line under ancestors of ancestors. No arbitrary-Core reduction or whole credit. |
| §13.B.3 | [Actual relative interpreted tail](preserved-codex/13b3-relative-interpreted-tail/README.md) | Transports the genuine packed TailType Good property, its literal bounds and original earlier elementary cut at the same indices and ordinals through the same-arity parameter-free interpretation. Gives the actual interpreted sequence, early points and point cut, without Skolem, hull or forcing construction, sharp transfer or whole theorem. |
| §16.4.10 | [Actual indexed augmented pivot history](preserved-codex/16410-doucha-augmented-pivot-history/README.md) | Genuine initial state, progressive reserve and complete model-coded indexed stage history under strict slack. No norm, host or numbered credit. |
| §4.10.1 | [Actual canonical bottom values in the chart board](preserved-codex/4101-canonical-bottom-matches/README.md) | Proves the actual original chart board maps onto the fixed raw carrier and identifies a complete old target real with that match’s actual canonical source payload. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Original signed guard before density](preserved-codex/4101-guard-before-core/README.md) | Constructs the original finite signed witness word preserving all old coordinate signs and actual physical path prefixes before applying any pinned Core density theorem. No arbitrary-Core reduction or whole credit. |
| §8.8.1 | [Actual tested event integral](preserved-codex/881-observation-event-integral/README.md) | Verifies equality of the two actual tested finite-law graphs in the same original measure for all Borel A and E, including the given history cylinder intersected with A. No posterior J or complete numbered theorem. |
| §8.11.1 | [Actual finite positive lift](preserved-codex/8111-zero-finite-positive-lift/README.md) | Works on the actual shared absolute-True original-tree region, gives genuine finite positive projection, conditional labels and truncations on the safe even Success lane. No phase switch, global strategy, complete cover or full numbered result. |
| §10.7.7 | [Actual crossed survivor wires](preserved-codex/1077-caprace-crossed-survivor-wires/README.md) | For an actual live surviving route, characterizes route saturation and its two crossed components by original parity and side, with exact arbitrary surviving address/side readback. No boundary successor, stem-only polarization, T/switch or weld classification, topology or whole theorem. |
| §4.10.1 | [One Core window for every finite old-path continuation](preserved-codex/4101-core-continuations/README.md) | On the fixed original canonical carrier, chooses one actual dense Core refinement first. Every subsequent internally finite length roster of distinct old paths can then be realized simultaneously in that same window, extending the actual closed match. No new-target slot construction. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual ancestor list of one requested target](preserved-codex/4101-requested-ancestors/README.md) | Constructs the complete model-internal finite physical ancestor list of one genuinely active target demand, including the requested slot, without supposing closure in advance. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Fresh scalar and closed matching append](preserved-codex/4101-fresh-scalar/README.md) | Constructs a definable original scalar cutoff above every occupied source packet and an exact same-action closed matching append after the target ancestors have been visited. No arbitrary-Core reduction or whole credit. |
| §13.B.3 | [Actual relative interpreted cut](preserved-codex/13b3-relative-interpreted-cut/README.md) | Gives free and bound structural translation for the parameter-free interpretation and proves one actual relative elementary cut `Elementary A (L_i[A]) A (L_κ[A])` under the supplied original cut data. It does not construct TailType, forcing, sharp transfer or the complete printed theorem. |
| §16.4.10 | [Stage-indexed Good states and local pivot seriality](preserved-codex/16410-doucha-augmented-pivot-serial/README.md) | Actual stage-indexed Good state and boxed local seriality, both active and inactive, with exact processed marks and cap. No encoded history, full fold or norm. |
| §4.10.1 | [Frozen split cutoff in the actual Core trial](preserved-codex/4101-frozen-split-trial/README.md) | Freezes strictly past the actual common source and target separating slots of the old paths and constructs a nonempty original next Core refinement that preserves those digits. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Distinct actual old limit rows](preserved-codex/4101-distinct-rows/README.md) | Extracts the actual duplicate-free old limit rows and proves all original row readouts are retained, with original canonical within-tree path distinction. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual continuation transport under a split](preserved-codex/4101-continuation-dense-lean/README.md) | Verifies literal original raw-limit maps and separation after a physical split, and preserves the original matching word as a prefix through an actual internal finite continuation. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Projected old-path continuation geometry](preserved-codex/4101-projected-roster/README.md) | Derives finite old-path pinning, genuine freshness and cross-track disjointness from the original duplicate-free reads and the actual split below the Core guard. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Distinct roster of old limit matches](preserved-codex/4101-distinct-old-matches/README.md) | Selects the original old limit matches by genuine internally finite first occurrences. The distinct roster retains every actual match and has no repeated output. No arbitrary-Core reduction or whole credit. |
| §16.4.10 | [Totality of the certified local pivot edge](preserved-codex/16410-doucha-local-pivot-total/README.md) | Exhaustive local boxed successor and actual stage edge graph for the two residue cases, with real Good, marks and cap. No stage history, all-node fold or norm. |
| §11.12.2 | [Actual ground rational-ray recipes](preserved-codex/11122-ground-ray-recipes/README.md) | Actual rational-indexed uniform ground recipes from explicit local interval witnesses, with exact ground ray and event readback including the empty and padding cases. No extension readback, agreement existence, preservation or whole theorem. |
| §17.9.5 | [Actual canonical fixed-arity fold](preserved-codex/1795-canonical-fixed-arity-fold/README.md) | For one supplied original arity, constructs the actual common internal domains and position reindexing with argument bijection, canonical right fold and exact bit and bank readback in the original same model. It does not identify arbitrary original axes with the canonical bank, produce an all-arity table or omitted guest, or prove the whole result. |
| §4.10.1 | [Exact transport of original physical path prefixes](preserved-codex/4101-path-prefix-transport/README.md) | Reads a genuine finite path prefix from its literal terminal slot and proves injectivity of actual moved original paths. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Simultaneous finite roster of path continuations](preserved-codex/4101-continuation-roster/README.md) | Completes all internally finite post-cutoff blocks of the given old-path roster in one closed matching, with the actual freshness and cross-track slot disjointness required by the statement. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Late continuation roster from original path agreement](preserved-codex/4101-late-roster-dock/README.md) | After the actual freeze and common cutoff, derives the old prefix pinning, late freshness, and source and target cross-track disjointness from agreement on actual old prefixes and the distinct exiting paths. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual limit paths of the canonical raw graph](preserved-codex/4101-canonical-paths/README.md) | Identifies every specified genuine canonical limit path as its original branch and proves original slot injectivity within the same rank. No arbitrary-Core reduction or whole credit. |
| §16.4.10 | [Certified active raw pivot successor](preserved-codex/16410-doucha-certified-raw-step/README.md) | True processed-mark graph and checked active raw pivot successor and local boxed Good edge, preserving earlier node reads. No all-case seriality, fold or norm. |
| §16.4.10 | [Certified inactive raw pivot successor](preserved-codex/16410-doucha-inactive-raw-pivot/README.md) | Exact inactive successor with unchanged rows/costs, genuine reserve and mark sentinel, and a first-order boxed edge. No combined seriality, all-node fold or norm. |
| §4.10.1 | [Fresh physical slots past the old path cutoff](preserved-codex/4101-late-slots-fresh/README.md) | Proves genuine source and target freshness at a late same-tree rung after every old path prefix has been frozen, for an arbitrary prescribed new target path. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Physical continuation of a finite old-path suffix](preserved-codex/4101-continuation-block/README.md) | Extends the actual physical matching along an arbitrary internally finite requested suffix of one old path. It preserves old matches and true ancestor closure without supplying a new global action. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Core trial with all old path prefixes frozen](preserved-codex/4101-frozen-core-trial/README.md) | Constructs a genuine next arbitrary Core signed refinement with the full old physical path freeze. It does not yet realize every new request in that refinement. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [First-order coding of closed physical match shape](preserved-codex/4101-closed-shape-code/README.md) | Codes the literal physical matching, target ancestry closure and rank incidences for arbitrary internal finite roster induction. No arbitrary-Core reduction or whole credit. |
| §16.4.10 | [Certified next stripped pivot state](preserved-codex/16410-doucha-narrow-certified-advance/README.md) | One certified stripped step with exact pivot payload, same word/scan and ambient budget. No boxed or serial execution or norm. |
| §4.10.1 | [Actual old matched limit path roster](preserved-codex/4101-extract-old-paths/README.md) | Extracts the complete internally finite roster of previously matched original raw limits from the literal matching word and a genuine completion. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Common cutoff for all old limit paths](preserved-codex/4101-whole-roster-cutoff/README.md) | Constructs a single internally finite cutoff for the entire old roster, avoiding old incidence ranks and separating both source and temporary target paths. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Closed continuation at one old path digit](preserved-codex/4101-continuation-step/README.md) | Realizes the next requested digit at an arbitrary old-path rank with the original matched prefixes and every earlier match preserved, giving a genuine closed extension. No arbitrary-Core reduction or whole credit. |
| §16.4.10 | [Joint selected pivot and ambient budget certificate](preserved-codex/16410-doucha-ambient-certified-pivot/README.md) | One shared selected construction supplies the original ambient scans and bound, the literal pivot and remaining diagonal rows, unchanged unselected rows and costs, and common slack estimates. No seriality or norm. |
| §10.7.7 | [Actual Raw/Bank component-orbit classification](preserved-codex/1077-caprace-raw-bank-orbits/README.md) | Classifies the actual Raw/Bank component as a J orbit or its reversed J orbit. A component has either one orbit with exactly two free occurrences or two disjoint interchanged stem-only orbits, including the checked empty and parallel-edge cases. No T/switch quotient classification, topology, geometry or complete numbered theorem. |
| §13.B.3 | [Actual relative predicate-class cut](preserved-codex/13b3-relative-predicate-class/README.md) | For the supplied original elementary Y, derives the lower successor-limit cut, reflects the original decoding and bounds, and gives the exact fixed-unary-formula trace for the original relative constructible class. No general formula transfer, forcing, sharp transfer or complete numbered theorem. |
| §8.8.1 | [Actual observation event kernel](preserved-codex/881-observation-event-kernel/README.md) | Constructs the normalized event kernel for the same original NativeFair measure, with exact original cylinder readback and model-coded Borel readback for all raw events. No posterior extension or whole printed result. |
| §8.11.1 | [Actual finite negative lift](preserved-codex/8111-zero-finite-negative-lift/README.md) | Derives the least witnessed prefix, the full original-tree residual certificate, and the legal finite lift, with projection, conditional uniqueness, truncation and successor readback. Its graph starts at the actual witness; no global strategy, full cover or numbered result is asserted. |
| §11.12.2 | [Actual rational layer and closed-union trace](preserved-codex/11122-closed-union-trace/README.md) | Actual same-extension rational-open layers and closed Fσ/Gδ roster operations, including repeated and padded rows, the all-padding case, and literal trace at old points. Includes the original fair-product instance. No general Borel recursion, agreement or measure and forcing preservation. |
| §4.10.1 | [Mixed canonical physical child placement](preserved-codex/4101-mixed-warm-child/README.md) | Constructs the canonical template and realizes all specified literal raw signs at a nonterminal addressed successor for the two actual admissible finite neighbor rosters. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Closed old-path matching through the cutoff](preserved-codex/4101-closed-path-freeze/README.md) | Extends the actual ancestor-closed matching by all old path prefixes through the given cutoff, proving closure under genuine target ancestors and preserving the same temporary action. No arbitrary-Core reduction or whole credit. |
| §16.4.10 | [Progressive internal pivot budget reserve](preserved-codex/16410-doucha-progressive-reserve/README.md) | Actual internal finite progressive reserve including the empty schedule, exact initial charge and unused positive slack below the supplied larger target; not serial execution or a norm. |
| §4.10.1 | [Canonical first-occurrence templates for mixed demands](preserved-codex/4101-mixed-template/README.md) | Actual admissible finite mixed neighbor rosters yield a separated first-occurrence canonical template with the old physical parent; no arbitrary-Core extension or whole credit. |
| §16.4.10 | [Bounded flag-free pivot state and Good graph](preserved-codex/16410-doucha-pivot-good-graph/README.md) | Three original strict and named-kernel checked modules: actual bounded flag-free state box and coded Good graph, with initial and literal one-step readback; no seriality, budget reserve, all-node fold or norm. |
| §4.10.1 | [Physical restriction under semantic aliases](preserved-codex/4101-restriction-semantic-congruence/README.md) | Proves exact congruence of a whole physical restriction when replacing semantic aliases, including retained keys and the optional addressed parent. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Semantic identity of emitted physical words](preserved-codex/4101-physical-word-semantics/README.md) | Actual emitted U(b) preserves the ordered semantic data, including the original marker and parent cases. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Transfer to the first-occurrence canonical template](preserved-codex/4101-canonical-demand-transfer/README.md) | Actual first-occurrence record replacement preserves the literal compiled finite physical bit requests. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Converse original record semantic identity](preserved-codex/4101-record-equality-back/README.md) | Shows the converse semantic identity for exact actual records on the original diagram. No arbitrary-Core reduction or whole credit. |
| §4.10.1 | [Actual canonical adjacency](preserved-codex/4101-canonical-observations/README.md) | On the original canonical roster, genuine raw edge truth is equivalent to the actual designated rank and slot lookup. No prefix, Core, or whole result. |
| §4.10.1 | [Actual mixed canonical child](preserved-codex/4101-actual-mixed-child/README.md) | For actual indexed upper and lower neighbors and a semantically valid first-occurrence separated template, an arbitrarily fresh literal child in the prescribed physical fiber gives exactly the requested same-canonical-raw signs. No arbitrary guard/Core range. |
| §4.10.1 | [Actual record payload identity](preserved-codex/4101-record-payload-identity/README.md) | Literal logical record equality at the same rank and parent gives equality of its actual semantic ordered fields and of its visible physical label. No Core range or whole claim. |
| §4.10.1 | [Actual renderer alias invariance](preserved-codex/4101-render-semantic-congruence/README.md) | Original finite word rendering preserves exact tags, vectors and order for semantically identical arbitrary model-finite inputs and tests at actual adjacent ranks. Whole restriction and Core placement not claimed. |
| §8.8.1 | [Actual tested observation next-bit readback](preserved-codex/881-observation-history-next-bit/README.md) | Under original AD and obstruction, the same unique NativeFair and common Borel lawful denominator bank give exact weighted integral for the tested next-bit history. No second observation, wider history theorem, or whole printed result. |
| §8.11.1 | [Actual guarded fixed announcement](preserved-codex/8111-zero-fixed-announcement/README.md) | Exact guarded fixed-announcement and relative theorems: once in the actual attractor at or after reply, the path avoids P. No global strategy map, nontrivial cover, Borel theorem, or complete numbered result. |
| §11.12.2 | [Actual rational-open trace](preserved-codex/11122-rational-open-trace/README.md) | Actual same-extension rational-open book and measurable union, old-point trace, exact all-pad empty case and original fair-product specialization. No general Borel recursor, agreement or preservation. |
| §13.B.3 | [Actual bounded predicate history](preserved-codex/13b3-relative-predicate-history/README.md) | Actual bounded history on the same X for an independent predicate, with exact external membership pairs, soundness, uniqueness, coherent restrictions and original decoded-A specialization. No full L[A] identification, forcing, sharp transfer or whole. |
| §10.7.7 | [Actual certified first-return excursion](preserved-codex/1077-caprace-first-return-excursion/README.md) | Actual first-positive return under the original J, with earlier positive steps at stem sites and the original finite T/switch/terminal sigma excursion. The converse takes a certified excursion. No arbitrary path converse, topology, disk Euler or whole. |
| §17.9.5 | [Actual supplied one-arity embedding images](preserved-codex/1795-one-arity-embedding-images/README.md) | For a supplied internal guest, embedding, basis and bounds, constructs both actual same-model lookup directions, unique fold, distance gauge, two neighborhood bounds and exact membership-bit comparison at one arity. No omitted guest, simultaneous arity bank or whole. |
| §4.10.1 | [Actual addressed successor packet](preserved-codex/4101-addressed-packet/README.md) | Every logical successor record occurs at an original physical child of any prescribed parent word, preserving the exact inherited prefix, label and word. No arbitrary Core or whole theorem. |
| §4.10.1 | [Actual fresh canonical child packet](preserved-codex/4101-fresh-canonical-child/README.md) | The original first-occurrence enumeration is stable under the chosen scalar change, and the exact resulting packet occurs in the prescribed genuine physical child fiber. No range or numbered clause. |
| §4.10.1 | [Actual all-rank raw successor assembly](preserved-codex/4101-physical-edge-rows/README.md) | Constructs the original raw diagram from actual rendered packet and endpoint arrays; reads successor bits via the literal T(r,L,U restriction). No coherent global support or Core realization. |
| §4.10.1 | [Actual global successor packet roster](preserved-codex/4101-physical-packet-roster/README.md) | Constructs one model family for every rank and slot, deriving addressed labels and words from the native parent chain. No full prefix or Core theorem. |
| §4.10.1 | [Actual canonical bottom bank](preserved-codex/4101-canonical-bottom-bank/README.md) | Exact injective first-occurrence roster of all original bottom payloads with the corresponding label and word row, including reserved empty payloads. |
| §4.10.1 | [Actual canonical limit branch](preserved-codex/4101-canonical-limit-packet/README.md) | Establishes the genuine physical canonical limit branch for prescribed finite prefix and free word using the literal global packet roster. |
| §4.10.1 | [Actual canonical limit roster](preserved-codex/4101-canonical-limit-roster/README.md) | Builds a model omega-bijection for the physical canonical branch family at each allocated limit without duplicate aliases. |
| §4.10.1 | [Actual all-rank canonical raw point](preserved-codex/4101-canonical-raw-point/README.md) | Constructs one definable internal same-carrier X→X graph with the original canonical rosters. No prefix preservation, Borel graph, or image in Core. |
| §4.10.1 | [Actual moved-coordinate readback](preserved-codex/4101-moved-coordinate/README.md) | Reads exact original bottom payload, successor bit at both endpoints and limit digit at each matched physical slot. Not arbitrary Core realization or whole. |
| §4.10.1 | [Actual signed-row matching certificate](preserved-codex/4101-matching-certificate/README.md) | The actual arbitrary signed row is forced for each completing original action when exact slot, edge, and path matches witness its tests. It does not construct those matches at an arbitrary Core stage. |
| §16.4.10 | [Actual narrow next-node splice after a previous step](preserved-codex/16410-doucha-narrow-next-node/README.md) | Original next distinct node replacement with its local simplicity, preserving products and other rows and costs. No global iteration or whole. |
| §10.7.7 | [Actual pre-weld occurrence presentation](preserved-codex/1077-caprace-preweld-occurrence/README.md) | Exact RawOnly same-cut generators and occurrence quotient plus isolated root equivalent to PreWeld. No reverse rho, weld topology or whole. |
| §13.B.3 | [Actual same-level relative Def family](preserved-codex/13b3-relative-def-family/README.md) | Actual existence and uniqueness of the family on original same W.X for D,P, formula and decoded A. No recursion/history, transfer or whole. |
| §4.10.1 | [Actual temporary Core trial](preserved-codex/4101-temporary-core-guard/README.md) | Genuine moved same-joint-class raw point and nonempty signed row in actual chosen Core test, preserving specified observations and physical path digits. No full old data or cover. |
| §17.9.5 | [Actual ordinary weight-to-roster construction](preserved-codex/1795-ordinary-weight-roster/README.md) | Constructs internal bounded host roster and joint witnesses from the original internal tuple set, per-host weights and shorter lists. No omitted guest, membership-bit comparison or whole. |
| §4.10.1 | [Actual original address-depth schedule](preserved-codex/4101-actual-address-depth/README.md) | The genuine original physical addresses and parents admit the internally finite earlier-ancestor order with every originally selected slot represented. No final map into arbitrary Core is claimed. |
| §4.10.1 | [Actual ancestor-closed temporary physical matching](preserved-codex/4101-temporary-tree-completion/README.md) | One actual original same-carrier TreeAction completes every matched pair in an arbitrary genuine internally finite ancestor-closed source roster. The required order and parent exposure are derived, not assumptions. This temporary completion ignores data targets and does not land a graph in arbitrary dense Core or complete the printed claim. |
| §11.12.2 | [Actual retained symbol and position lookup](preserved-codex/11122-retained-symbol-position-lookup/README.md) | Exact same-extension NamedBits and generic lookup including repeats, padding and empty default; no code transfer, original agreement or whole. |
| §4.10.1 | [Actual model-finite depth sorting](preserved-codex/4101-depth-sort/README.md) | Genuine internally finite stable depth coverage, with every original physical slot retained. No entire Core range. |
| §8.11.1 | [Actual set-alphabet open reachability](preserved-codex/8111-set-alphabet-open-reachability/README.md) | Genuine internal reachability ranks, relative parity and original defensive subtree outside Challenge.Second. No eventual strategy refinement, full cover, Borel or whole. |
| §4.10.1 | [Actual one-step finite tree matching extension](preserved-codex/4101-finite-tree-extension/README.md) | Adds the next actual free/root/parent-aligned pair, preserving the existing ancestor-closed matching. No full schedule or Core range. |
| §4.10.1 | [Actual ancestor-ordered temporary matching completion](preserved-codex/4101-ordered-temporary-completion/README.md) | One original TreeAction completes any genuine internally finite ancestor-ordered schedule, even with duplicates. No arbitrary reordering or Core range. |
| §13.B.3 | [Actual same-level independent predicate truth](preserved-codex/13b3-relative-predicate-truth/README.md) | Fixed relativeDefMember and individual Def with a separate actual predicate on the same W.X, including original A. No all-Def family, hierarchy, forcing, or whole. |
| §4.10.1 | [Actual free-rank slot action](preserved-codex/4101-free-slot-action/README.md) | Transposes two genuine physical slots at an unallocated rank and fixes every other slot. No full Core placement. |
| §10.7.7 | [Actual raw rotation before welding](preserved-codex/1077-caprace-raw-rotation-preweld/README.md) | Forward pre-weld rho descent and exact raw/weld partition with restricted equality off weld. No reverse rho, topology or whole. |
| §4.10.1 | [Actual physical subtree action](preserved-codex/4101-physical-cone-action/README.md) | Genuine same-carrier two-sibling swap preserves and reflects all actual parents, fixes other ladders/ranks. No global finite completion or Core placement. |
| §4.10.1 | [Actual original TreeAction composition](preserved-codex/4101-tree-action-compose/README.md) | Real internal original TreeAction composition with exact parent preservation. No arbitrary dense range. |
| §4.10.1 | [Actual physical cone support](preserved-codex/4101-cone-support/README.md) | Recognizes descendants by the literal old prefix and fixes every slot outside both swapped cones. No whole-tree placement. |
| §8.8.1 | [Actual equality of finite observation Borel laws](preserved-codex/881-observation-borel-integral/README.md) | Same original cutoff/basis and native Fair μ, equality of genuine finite observation laws on all actual Borel E. No enlarged histories, RN or failure-code exclusion. |
| §4.10.1 | [Actual physical child-fiber enumeration](preserved-codex/4101-physical-child-fiber/README.md) | Actual fixed original parent at allocated rank, with a bijection between internal digits and precisely its extension slots and exact inverse last digit. No full tree or Core map. |
| §4.10.1 | [Actual prefix-preserving subtree word swap](preserved-codex/4101-subtree-word-swap/README.md) | Original word involution swaps exactly two specified child digits, commuting with every lower restriction. No full TreeAction or Core map. |
| §11.12.2 | [Actual restricted ground index roster](preserved-codex/11122-ground-index-roster/README.md) | Exact original ground bijection, list recovery on E′, old membership and countability including the zero marker. No agreement, extension measurability, forcing or whole. |
| §4.10.1 | [Actual single-roster matching completion](preserved-codex/4101-finite-permutation/README.md) | One original internal omega permutation completes the prescribed finite same-rank matching, with exact retained pairs. No whole-tree or Core action. |
| §16.4.10 | [Actual one-node ambient tree reconstruction and budget](preserved-codex/16410-doucha-ambient-pivot-tree/README.md) | Actual single-node tree reconstruction with both products, all row roles and full budget; unchanged old tree law iff the selected endpoint tests, not automatic. No norm or whole. |
| §4.10.1 | [Actual physical limit vertex](preserved-codex/4101-limit-actual-path/README.md) | One original physical limit path extends the prescribed prefix and realizes intrinsic parent/child incidences and consistent next-rank edges under old-digit agreement. No Core or whole. |
| §8.11.1 | [Actual closed-challenge arena](preserved-codex/8111-closed-challenge-arena/README.md) | Actual pruned challenge tree and model-finite fixing/clopen decision for supplied internally closed payoff and Choice. No full cover, strategy lift or whole. |
| §16.4.10 | [Actual full ambient budget for one selected-node splice](preserved-codex/16410-doucha-ambient-splice-budget/README.md) | Actual single-node whole ambient budget and all-cut balance under a strictly larger bound. No arbitrary tree-law, norm or whole. |
| §4.10.1 | [Actual physical bottom vertex placement](preserved-codex/4101-bottom-physical-placement/README.md) | An actual original bottom payload meets any prescribed cylinder and the checked finite upper bits, avoiding empty reserves. No class map or whole. |
| §4.10.1 | [Actual ordinal successor logical record roster](preserved-codex/4101-ordinal-record-roster/README.md) | Exact internal omega-bijection of original successor logical records, with first-occurrence enumeration removing aliases. No physical placement or whole result. |
| §13.B.3 | [Actual two-track parity on the same relative level](preserved-codex/13b3-relative-two-track-parity/README.md) | Actual left-ordinal tags and exact two-track split/readback of five original outputs using one formula on W.X. No higher hierarchy, forcing or whole result. |
| §10.7.7 | [Actual Joint normal-form quotient equivalence](preserved-codex/1077-caprace-joint-normal-form/README.md) | Actual quotient equivalence with both inverse laws and the exact generated original seam/root-weld relation. No unique unquotiented representative, topology or whole. |
| §4.10.1 | [Actual logical limit endpoint occurrence](preserved-codex/4101-limit-endpoint-placement/README.md) | The genuine typed internal logical limit branch keeps the exact previously realized prefix, reads the original lifted words plus complete upper tests and realizes the finite upper bits at an arbitrarily fresh numeral. It does not yet realize the physical omega path or arbitrary Core. |
| §4.10.1 | [Actual original ordinal-zero wire](preserved-codex/4101-bottom-ordinal-wire/README.md) | At actual original rank zero there are no extra markers, the literal root and digit describe the original wire, and the same original causal RawEvaluation agrees with rawPath. This does not prove bottom physical placement into arbitrary Core. |
| §17.9.5 | [Actual ordinary host normalization](preserved-codex/1795-ordinary-host-normalization/README.md) | Same-extension ordinary host structure and obstruction from an actual bounded presentation and indexed global bases. No arbitrary presentation synthesis, guest completion or whole. |
| §16.4.10 | [Actual ambient lift of one positive selected pivot](preserved-codex/16410-doucha-ambient-positive-pivot/README.md) | Actual ambient right-word lift preserves unselected data, boundary cuts and both global products, and transports the selected positive budget. No combined budget or whole. |
| §4.10.1 | [Actual upper-only endpoint placement receiver](preserved-codex/4101-upper-only-placement/README.md) | Actual endpoint upper-only realization with a word containing the complete tests, using one fresh scalar. No endpoint physical map. |
| §11.12.2 | [Actual ground-symbol thinning from supplied agreement](preserved-codex/11122-ground-symbol-thinning/README.md) | Same-model agreement and universal nullity yield a common null patch, internally countable C and retained no-null-hull. No agreement construction, forcing or whole. |
| §4.10.1 | [Actual terminal successor placement](preserved-codex/4101-terminal-successor/README.md) | The exact genuine final-rank successor realizes the complete separated finite lower family, without requiring any upper rank, plane or word. It does not establish full class-block placement or a Core range. |
| §4.10.1 | [Actual dense Core path-preserving refinement](preserved-codex/4101-path-guard-core/README.md) | The genuine nonempty original signed cylinder refining a finite roster of rank-labelled fixed paths meets the next actual Core test and forces all requested path digits on the same carrier. Construction of a data-preserving match into the refinement is not claimed. |
| §8.8.1 | [Actual observation martingale and open readback](preserved-codex/881-one-row-observation-martingale/README.md) | Original least observation, Borel cell ratios and conull limit; stopped simple integrals recover marked mass on observation-open events. No general sigma-integral, failure-code exclusion or whole. |
| §16.4.10 | [Actual selected-node pivot replacement with positive budget](preserved-codex/16410-doucha-positive-pivot-budget/README.md) | Actual selected right word pivot replacement, preserved products and positive token budget under strictly larger bound. No ambient splice, norm or whole. |
| §4.10.1 | [Exact full physical upper-record readback](preserved-codex/4101-upper-record-readback/README.md) | Equal complete physical upper restrictions recover all actual fields and ordered entries with all keys present. No converse or full range. |
| §4.10.1 | [Actual common upper-field test roster](preserved-codex/4101-upper-field-roster/README.md) | One exact test word carries all upper keys and separating digits in every visible word field; they survive candidate insertion. |
| §4.10.1 | [Actual semantic upper-record reflection](preserved-codex/4101-upper-semantic-placement/README.md) | With the generated common tests, equality of genuine physical upper restrictions reflects the actual semantic parent, main word and original ordered triples. Raw alias indices alone are ignored. No class block or Core placement. |
| §4.10.1 | [Actual mixed finite successor placement](preserved-codex/4101-mixed-physical-placement/README.md) | An arbitrarily fresh, genuine typed successor record realizes both incident finite families at proper consecutive ranks with parent fixed. Actual visible restriction separation follows from distinct old semantic endpoints instead of being assumed. Class-block placement and arbitrary dense Core are not established. |
| §8.11.1 | [Actual internal game-covering calculus](preserved-codex/8111-internal-game-coverings/README.md) | Internal set-alphabet tree covers, exact composition/play lifting and native Inside/Wins bridge, from supplied covers and covered winner. No nontrivial closed cover, Borel closure or whole. |
| §4.10.1 | [Actual complete upper-key retention](preserved-codex/4101-all-keys-retained/README.md) | Retains every original upper triple when the test word contains all semantic keys, with exact original ordinal position readback. |
| §4.10.1 | [Actual emitted upper-word split](preserved-codex/4101-upper-rendered-word/README.md) | Exact least distinguishing original digit or tag separates actual emitted upper words. No full record comparison or Core range. |
| §4.10.1 | [Actual finite upper-word separator roster](preserved-codex/4101-upper-word-roster/README.md) | A single actual finite lower-test word separates all unequal emitted upper words in the given roster. No full upper fields or Core range. |
| §4.10.1 | [Actual inserted main window](preserved-codex/4101-physical-main-window/README.md) | Exact physical main window under arbitrary addressed parent and later triples. No complete upper-field comparison or Core placement. |
| §13.B.3 | [Actual marked single-track width-free readback](preserved-codex/13b3-relative-single-track-width/README.md) | On the same W.X and supplied original marked ordinal track, derives its unique genuine square width and reads relation and root without a width parameter. No combined tracks, forcing or whole result. |
| §10.7.7 | [Actual forward Joint representative cover](preserved-codex/1077-caprace-local-bank-joint-cover/README.md) | Genuine forward localJoint/exterior descent and surjective orbit/root/strict-stem representative forms, with seams allowed to overlap. No reverse kernel, topology or whole. |
| §11.12.2 | [Actual guarded total symbol projections](preserved-codex/11122-guarded-symbol-projections/README.md) | Exact internal total Borel coordinate maps, checked signed-zero default and original chart lookup. No ground agreement, preservation or whole. |
| §16.4.10 | [Actual local signed symmetrization-admissible roster](preserved-codex/16410-doucha-sym-admissible-roster/README.md) | Actual original same-factor ordered residue and cost scans at one node, selected right product is identity. No pivot replacement, mixed norm or whole. |
| §16.4.10 | [Actual within-factor cyclic-pivot cut comparison](preserved-codex/16410-doucha-cyclic-pivot-cut/README.md) | Actual suffix and two-sided cut comparison with the same original positive total; equal rows stay diagonal. No pivot replacement, norm or whole. |
| §4.10.1 | [Actual lower-word key readback](preserved-codex/4101-lower-word-readback/README.md) | Recovers a genuinely kept old key by its unique visible numeral, including every original position after ordered deletion. Not unrestricted finite separation. |
| §4.10.1 | [Actual finite distinct key roster](preserved-codex/4101-chosen-key-roster/README.md) | Actual internally finite distinct semantic keys cover the given list and retain each surviving row’s visible unique numeral; no Core placement. |
| §4.10.1 | [Actual finite lower-demand separation](preserved-codex/4101-lower-family-placement/README.md) | One physical record keeps all native semantic keys and separates actual ordered lower requests. No complete upper comparison or Core placement. |
| §16.4.10 | [Actual factor product cut from original budgets](preserved-codex/16410-doucha-factor-product-cut/README.md) | Actual within-factor product cut from the original row cuts and BudgetTape, including zero and positive branches. No mixed cut, norm or whole result. |
| §4.10.1 | [Actual whole finite path-roster freeze](preserved-codex/4101-freeze-roster/README.md) | One genuine ancestor-closed finite roster matching preserves actual physical ranks and parents across paths under the supplied TreeAction. No arbitrary Core extension. |
| §4.10.1 | [Actual ordinal rung spacing](preserved-codex/4101-rung-spacing/README.md) | Proves exact nonadjacency of actual allocated continuation rungs on the original ordinal schedule. No range theorem. |
| §4.10.1 | [Actual continuation slot separation](preserved-codex/4101-continuation-separation/README.md) | Original finite slot numbers reflect prefixes and separate physical continuations after the chosen cutoff. No range theorem. |
| §4.10.1 | [Actual limit-prefix raw cylinder](preserved-codex/4101-limit-prefix-cylinder/README.md) | One native finite limit path prefix compiles to a single exact signed physical basis cylinder; no Core placement. |
| §4.10.1 | [Actual high-scalar successor candidate](preserved-codex/4101-physical-candidate/README.md) | Actual typed successor meets supplied separated mixed bit demands with fixed parent and free high visible scalar; no unrestricted separation or Core placement. |
| §17.9.5 | [Actual ordinary product obstruction](preserved-codex/1795-ordinary-product-obstruction/README.md) | Same-extension graph decoding and product obstruction with supplied ordinary host basis, operations and guest laws. Does not produce arbitrary hosts or same-extension guests; no numbered credit. |
| §8.9.1 | [Actual failure code for supplied NoComputedInput](preserved-codex/891-no-computed-input-failure-client/README.md) | AD plus the literal premise yields a native failure code without Realizes or a target event law. Does not exclude NoComputedInput or close the whole result. |
| §16.4.10 | [Actual internal simple-row schedule and execution](preserved-codex/16410-doucha-execute-simple-rows/README.md) | Actual finite internal history removes the original base rows when each maximal residue component contains an exterior, preserving cuts, balance and products. No singleton cleanup, norm or whole result. |
| §16.4.10 | [Actual slim-to-simple signed-state assembly](preserved-codex/16410-doucha-slim-to-simple/README.md) | Covers marked and singleton internal signed cases, preserving flags, both products, each node and exact same-factor budgets. No arbitrary amalgam, norm or whole numbered result. |
| §4.10.1 | [Finite separating freeze cutoff](preserved-codex/4101-path-cutoff/README.md) | A genuine in-model cutoff preserves the old prefix, avoids occupied ranks and separates finite actual paths. No ancestor placement or full result. |
| §4.10.1 | [Actual parent-closed frozen prefix](preserved-codex/4101-physical-parent-freeze/README.md) | An actual finite parent-closed prefix under a supplied TreeAction, with original physical rung and parent readback. No construction of the action or whole result. |
| §4.10.1 | [Actual frozen ancestor closure](preserved-codex/4101-frozen-ancestors/README.md) | Original positioned prefix freezes every active physical parent, and the continuation slot satisfies the strict cutoff. No multi-roster placement or whole. |
| §10.7.7 | [Actual continuous parametrizations of existing routes](preserved-codex/1077-caprace-continuous-route-parametrization/README.md) | Exact original path parametrizations and endpoint/signed-center intersections only; no joint topology or whole. |
| §13.B.3 | [Actual bounded address-track reader on the relative carrier](preserved-codex/13b3-relative-bounded-address-track/README.md) | Actual same-X address graphs and unique readback with supplied true width; no width recovery or whole. |
| §11.12.2 | [Actual coordinate thinning with one countable symbol set](preserved-codex/11122-coordinate-thinning/README.md) | Same-model one countable C and source null patch under original universal nullity; no ground agreement, preservation or whole. |
| §4.10.1 | [Actual physical successor label and word readout](preserved-codex/4101-physical-label-word/README.md) | Actual physical L(b) and U(b), with exact scalar-only variation. |
| §4.10.1 | [Actual original physical two-way lookup join](preserved-codex/4101-physical-lookup-join/README.md) | One fixed actual physical lookup for both original bit directions; finite separation remains explicit. |
| §4.10.1 | [Actual safe cutoff on an original limit ladder](preserved-codex/4101-safe-rung-cutoff/README.md) | Exact original safe rung cutoff around all occupied ranks. |
| §8.11.1 | [Actual internal open-board determinacy](preserved-codex/8111-internal-open-determinacy/README.md) | Actual internal winner for OpenHit/IsOpen; relative client under genuine inner openness. No general Borel decision, lower inequality or whole. |
| §16.4.10 | [Actual maximal residue component partition and adjacent transfer](preserved-codex/16410-doucha-residue-partition/README.md) | Actual residual interval partition, last marked row and single value-preserving adjacent transfer. |
| §4.10.1 | [Actual mixed rank-labelled lookup demands](preserved-codex/4101-rank-labelled-demands/README.md) | Actual simultaneous finite rank-labelled lookup demands in the original grammar. |
| §4.10.1 | [Actual isolated visible integer in a physical record](preserved-codex/4101-physical-integer/README.md) | Actual visible-integer variation with all other physical packet fields unchanged. |
| §4.10.1 | [Actual full Borel physical successor record restriction](preserved-codex/4101-physical-record-restriction/README.md) | Actual full original Borel record restriction b|U, with exact retained fields and no Core placement. |
| §16.4.10 | [Actual descending-depth sweep with identity at every node](preserved-codex/16410-doucha-descending-depths/README.md) | Actual all-depth sweep on the original signed-tree instance, preserving the paired data; no norm or whole. |
| §4.10.1 | [Actual canonical successor rendering primitives](preserved-codex/4101-successor-render-primitives/README.md) | Exact canonical alias and genuine three-sort successor rho. |
| §4.10.1 | [Actual Borel physical key positions and ordered filtering](preserved-codex/4101-physical-key-borel/README.md) | True semantic U key positions and exact ordered key filtering. |
| §4.10.1 | [Actual Borel rendering vectors with internal trace](preserved-codex/4101-render-vectors/README.md) | Actual rendering vectors, nominal readback and Borel internal trace. |
| §4.10.1 | [Actual rendered restriction word tags and ordered rho](preserved-codex/4101-rendered-restriction-words/README.md) | True physical restriction-word tags and exact ordered rho. |
| §16.4.10 | [Actual execution of one native depth sweep](preserved-codex/16410-doucha-execute-one-depth/README.md) | Actual internally executed one-depth sweep with identity and preserved deeper state. |
| §11.12.2 | [Actual same-model normalized atomless restriction](preserved-codex/11122-normalized-atomless-restriction/README.md) | Measurable atom complement, zero branch and genuine positive normalization with exact restriction-null equivalence; no preservation or whole. |
| §13.B.3 | [Actual ordinal multiplication in the original relative carrier](preserved-codex/13b3-relative-ordinal-multiplication/README.md) | Actual same-W.X multiplication history, formula and unique value; no track, transfer or whole. |
| §4.10.1 | [Actual exhaustive native successor-alphabet cases](preserved-codex/4101-successor-alphabet/README.md) | Original successor alphabet cases, aliases and exact rho separation. |
| §4.10.1 | [Exact uniform Borel operations for finite rendering](preserved-codex/4101-finite-render-borel/README.md) | Uniform original-basis Borel finite rendering operators with native trace. |
| §10.7.7 | [Actual oriented surviving occurrence chains](preserved-codex/1077-caprace-oriented-surviving-chains/README.md) | Exact finite occurrence-route intersections and degree-two complement; no topology or whole. |
| §16.4.10 | [Actual first-order sweep state and bounded internal serial history](preserved-codex/16410-doucha-sweep-states/README.md) | Actual single-step state and bounded internal serial history, before any complete scheduler run. |
| §4.10.1 | [Actual finite word separating chosen upper classes](preserved-codex/4101-upper-separation-word/README.md) | Actual finite lower-word separation of chosen genuine upper classes. |
| §4.10.1 | [Actual native deleted-key restriction step](preserved-codex/4101-record-key-filter/README.md) | Actual native deleted-key filtering for the original triples. |
| §8.11.1 | [Actual same-ω relative model and coded-board transfer](preserved-codex/8111-relative-board-transfer/README.md) | One genuine L[p] for the coded board family; any existing winner transfers. No inner determinacy, lower inequality or whole. |
| §4.10.1 | [Actual original-basis Borel successor rho](preserved-codex/4101-successor-digit-borel/README.md) | Actual uniform original-basis Borel successor digit, before record restriction. |
| §4.10.1 | [Actual finite singleton marker separation](preserved-codex/4101-singleton-restriction/README.md) | Actual internal finite singleton tester separation with repeats. |
| §16.4.10 | [Actual internal depth roster and four-way sweep schedule](preserved-codex/16410-doucha-sweep-schedule/README.md) | Actual four-way depth schedule, preservation and gapless last identity; no complete sweep or metric theorem. |
| §4.10.1 | [Actual original successor digit and kernel readout](preserved-codex/4101-successor-digits/README.md) | Exact original successor digit and earlier-parent kernel on true lower letters. |
| §11.12.2 | [Actual internally countable roster of all point atoms](preserved-codex/11122-countable-point-atoms/README.md) | Same-model roster and all-tier union with exact membership and internal countability; no atomless remainder or whole. |
| §13.B.3 | [Actual ordinal addition in the original relative carrier](preserved-codex/13b3-relative-ordinal-addition/README.md) | Actual internal history and unique ordinal sum on the same W.X, no multiplication, track or whole. |
| §16.4.10 | [Actual left-seam transfer and deeper-node preservation](preserved-codex/16410-doucha-depth-seams/README.md) | Actual left seam at the final boundary and exact deeper-node invariance for both seams. |
| §4.10.1 | [Actual logical limit-record line with a reserved finite prefix](preserved-codex/4101-limit-free-branch/README.md) | Actual logical limit messages along a free internal record line, preserving the reserved prefix. |
| §4.10.1 | [Actual full recovery of a logical limit record line](preserved-codex/4101-limit-branch-injective/README.md) | Exact whole logical limit word and old-prefix recovery from the true line. |
| §10.7.7 | [Actual two-page piece incidence and intersections](preserved-codex/1077-caprace-two-page-piece-intersection/README.md) | Exact original signed pieces, vertex coordinates and piece intersections; no concatenation, root weld, planarity or whole. |
| §4.10.1 | [Actual complete local limit alphabet](preserved-codex/4101-limit-alphabet/README.md) | Actual local limit alphabet and one injective original ω-stream graph. |
| §4.10.1 | [Actual finite prefix messages at reached limit rungs](preserved-codex/4101-limit-messages/README.md) | True finite original rung messages with canonical lifts and persistent exact readback. |
| §4.10.1 | [Actual all-rank no-triples child record body](preserved-codex/4101-parented-children/README.md) | Actual no-triples child record with exact lifted parent, word and labels. |
| §4.10.1 | [Actual native stream for a limit letter](preserved-codex/4101-limit-actual-digits/README.md) | Actual limit-letter stream and exact original whole-class equivalence. |
| §4.10.1 | [Actual first-rung marker stream at a strict limit](preserved-codex/4101-limit-marker-digits/README.md) | Actual canonical limit marker stream and exact first-rung named value. |
| §11.12.2 | [Actual strict point-mass tier bound](preserved-codex/11122-single-point-atom-tier/README.md) | One literal same-model internal point-mass tier for every positive m, with size at most m; no all-tier union, thinning or whole. |
| §4.10.1 | [Actual ordinal parent-word lift](preserved-codex/4101-parent-word-lift/README.md) | Actual canonical injective parent-word lifts across original ordinal ranks. |
| §4.10.1 | [Actual internal ordinal word bank](preserved-codex/4101-ordinal-words/README.md) | Exact ordinal word bank including repetitions and nonstandard internal lengths. |
| §4.10.1 | [Actual Borel equality and first occurrences for ordinal alphabet names](preserved-codex/4101-first-alphabet-borel/README.md) | Exact same-source original-basis Borel equality and first occurrence of ordinal alphabet names. |
| §4.10.1 | [Actual logical successor record bank](preserved-codex/4101-successor-records/README.md) | Actual complete internal logical successor record bank, not physical placement. |
| §10.7.7 | [Actual marked-face local bank corner quotient](preserved-codex/1077-caprace-local-bank-corners/README.md) | Exact local quotient Fin(w+3), offsets and original reversed-bank endpoint readbacks; no global seams, planarity or whole. |
| §16.4.10 | [Actual endpoint value update through one right transfer](preserved-codex/16410-doucha-right-endpoints/README.md) | Actual tree endpoint revaluation and exact identity readback after one right transfer. |
| §4.10.1 | [Actual canonical ordinal marker-lift route](preserved-codex/4101-marker-lift-route/README.md) | Actual finite canonical marker route with genuine ordinal successor and limit cases. |
| §11.12.2 | [Exact price on actual rational half-open intervals](preserved-codex/11122-rational-half-open-interval-price/README.md) | Same-V G(A)=ν(A)=μ(t) for literal rational half-open intervals including zero width and endpoint one; no arbitrary Borel equality or whole. |
| §4.10.1 | [Actual marker spine on the original ordinal address plan](preserved-codex/4101-marker-spine/README.md) | Actual original address-plan marker roster. |
| §4.10.1 | [Actual internally enumerated ordinal alphabet](preserved-codex/4101-ordinal-alphabet/README.md) | Actual ordinal alphabet combining original E classes and marker values. |
| §4.10.1 | [Actual original ordinal alphabet and marker ownership](preserved-codex/4101-marker-ownership/README.md) | Exact same-diagram alphabet decomposition and marker ownership. |
| §16.4.10 | [Actual one-right transfer at a signed-tree node](preserved-codex/16410-doucha-right-transfer/README.md) | One actual budget-preserving right transfer at an internal node; no global slimness or metric result. |
| §16.4.10 | [Actual unweighted signed-factor balanced evaluation tree](preserved-codex/16410-doucha-signed-balanced-tree/README.md) | Actual balanced unweighted tree for internally finite words on the original signed inclusions; no metric or whole. |
| §4.10.1 | [Actual rank-local finite-block NOR closure](preserved-codex/4101-rank-local-nor/README.md) | Actual ordinal matrix closure from checked finite local gate blocks and earlier calls. |
| §4.10.1 | [Actual ordinal queries for local NOR blocks](preserved-codex/4101-actual-rank-queries/README.md) | Exact original ordinal query and local root setup. |
| §4.10.1 | [Actual successor NOR block](preserved-codex/4101-actual-successor-nor/README.md) | Actual ordinal successor block with genuine earlier-rank calls. |
| §4.10.1 | [Actual limit NOR block](preserved-codex/4101-actual-limit-nor/README.md) | Actual ordinal limit block with genuine lower-rank rung calls. |
| §4.10.1 | [Actual all-rank original-basis NOR comparison](preserved-codex/4101-all-rank-nor/README.md) | Actual all-rank original-basis equality and uniformly indexed rung comparison. |
| §11.12.2 | [Probability lower bound for actual rational open covers](preserved-codex/11122-rational-open-cover-lower-bound/README.md) | Same-V ν(A) is contained in the actual cover-cost cut for measurable A ⊆ U. No reverse inequality, outer preservation or whole. |
| §10.7.7 | [Actual signed address rotation and orbit readback](preserved-codex/1077-caprace-signed-address-rotation/README.md) | True original occurrence cycles and signed address orbit images, not planarity or whole. |
| §16.4.10 | [Actual first-order interval-tree induction interface](preserved-codex/16410-doucha-fo-tree-induction/README.md) | Exact first-order tree and balance tests plus internal exterior-count induction; the step remains separate. |
| §8.9.1 | [Actual AD excludes MissingSmallTest](preserved-codex/891-not-missing-small-test/README.md) | Genuine NullOutputs plus PrefixDetection in one small test; no NoComputedInput or whole. |
| §4.10.1 | [Actual same-source truth equations at all internal ranks](preserved-codex/4101-uniform-rank-equations/README.md) | Actual root, arbitrary successor, and nonzero limit truth equations on the original slots. |
| §4.10.1 | [Actual uniform original raw-test leaf circuit](preserved-codex/4101-uniform-raw-leaf/README.md) | Actual source-basis RawTest leaves uniformly over the original internal ordinal labels. |
| §16.4.10 | [Actual local interval and residual balance after insertion](preserved-codex/16410-doucha-local-balance/README.md) | Preservation of the actual local interval and residual laws through one checked insertion. |
| §4.10.1 | [Actual ordinal NOR circuit constructor](preserved-codex/4101-ordinal-gate-circuit/README.md) | Actual general ordinal NOR construction from its explicit local equations. |
| §4.10.1 | [Actual limit digit family in the original Borel basis](preserved-codex/4101-limit-digit-borel/README.md) | Actual limit-coordinate digit readback on the original basis. |
| §4.10.1 | [Actual original-basis limit-slot compiler](preserved-codex/4101-limit-slot-borel/README.md) | Actual address slot circuits and a conditional semantic equality splice. |
| §4.10.1 | [True ordinal-rank gate foundation](preserved-codex/4101-ordinal-gate-foundation/README.md) | Actual ordinal and phase descent implies original Founded. |
| §11.12.2 | [Actual same-model rational open-cover cost](preserved-codex/11122-rational-open-cover-cost/README.md) | Genuine internal rational-open catalog and bounded cover-cost cut; no ν comparison, outer preservation or whole. |
| Appendix A.2.1 | [Actual scheduled aligned central rosters](preserved-codex/a21-scheduled-rosters/README.md) | One configured stage with exact prefix/central columns and fiber counts, not complete Q4–Q6 or whole. |
| §4.10.1 | [Actual physical limit-path location decoder](preserved-codex/4101-limit-location/README.md) | The checked original same-model raw diagram has exact readback of the physical path slot and its genuine selected rung location. No semantic range map or whole. |
| §4.10.1 | [Actual same-model semantic limit splice](preserved-codex/4101-limit-semantic-splice/README.md) | The checked original evaluator can splice the true lower-rung semantic values into the actual limit value from the original uniform lower family. No Borel map or full result. |
| §4.10.1 | [Actual fixed-tower internal limit comparison](preserved-codex/4101-limit-rung-classes/README.md) | Actual original limit comparator over the fixed C/E tower. |
| §16.4.10 | [Actual internal interval-tree insertion from a supplied old tree](preserved-codex/16410-doucha-tree-insertion/README.md) | Actual conditional tree lift through one checked replacement, with exact residue and graph readback. |
| §8.9.1 | [Actual same-model oracle mixture law](preserved-codex/891-oracle-mixture/README.md) | Actual sampled pushforward makes the native joined-oracle outputs avoid every null Borel set; no PrefixDetection or whole. |
| §10.7.7 | [Actual supported corner tie equivalence](preserved-codex/1077-caprace-supported-corners-tie/README.md) | Both exact supported endpoint readbacks and original root, empty and wrap/cut behavior; not planarity or whole. |
| §8.7.4 | [Actual nonempty internal finite-row closed sections](preserved-codex/874-internal-nonempty-sections/README.md) | Positive closed alternative on the original row space; no NoClosedSplit, final matching or whole. |
| §16.4.10 | [Actual one-row collapse of a padded base return](preserved-codex/16410-doucha-padded-collapse/README.md) | Actual one-row product-preserving collapse with strictly fewer exterior positions and exact subwindow readback. |
| §4.10.1 | [Actual addressed parent value bank at rank six](preserved-codex/4101-parented-value-bank/README.md) | Actual bounded parent value bank and exact sixth-rank original evaluator comparison. |
| §4.10.1 | [Actual Borel self-comparison on the fixed sixth-ranked plane](preserved-codex/4101-parented-borel/README.md) | Actual fixed-sixth-rank Borel comparison for both root and true parented cases. |
| §8.11.4 | [Actual native DC relative tests and closed recurrence](preserved-codex/8114-native-dc-tests/README.md) | Exact original internal-DC relative-test, jump mass and recurrence tools, not the three-way equivalence or whole. |
| §4.10.1 | [Exact actual parented successor readout](preserved-codex/4101-parented-successor-readout/README.md) | Literal original physical successor value equality iff the selected neighbor sets and actual earlier parent option agree. |
| §11.12.2 | [Actual same-model rational interval pushforward](preserved-codex/11122-rational-interval-pushforward/README.md) | Literal rational half-open pullback and signed-cut interval law; no old agreement/thinning or whole. |
| §16.4.10 | [Actual maximal zero-label padding of a base return](preserved-codex/16410-doucha-zero-padding/README.md) | Actual internal maximal zero padding preserves the original same-factor base-return product. |
| §4.10.1 | [Actual early semantic comparisons of the original evaluator](preserved-codex/4101-early-semantic-chain/README.md) | Exact original evaluator comparison at actual ranks 2–5. |
| §8.9.1 | [Actual AD excludes RandomInCategory](preserved-codex/891-not-random-in-category/README.md) | Literal original second branch excluded under AD alone; this scoped proof is not the combined numbered result. |
| §4.10.1 | [Actual Borel semantic successor compiler](preserved-codex/4101-semantic-successor/README.md) | Exact generic successor membership and semantic equality, instantiated at rank three. |
| §4.10.1 | [Exact actual parentless successor readout](preserved-codex/4101-rooted-successor-readout/README.md) | Exact rooted original evaluator comparison with no parent. |
| Appendix A.2.1 | [Actual configured two-stage graded rosters](preserved-codex/a21-graded-configured-roster/README.md) | Exact original depth-two birth and no-birth labels/quotients; no all-depth Q6 or whole. |
| §16.4.10 | [Actual contiguous signed base-return](preserved-codex/16410-doucha-base-return/README.md) | Literal contiguous original base-return subword over actual signed factors, not the metric host. |
| §4.10.1 | [Actual early ranks of original physical addresses](preserved-codex/4101-first-address-ranks/README.md) | First actual higher physical address ranks and the possible rank-six parent. |
| §4.10.1 | [Actual internal third-cut output graph](preserved-codex/4101-three-sort-output/README.md) | One genuine internal graph with complete three-sort output readback. |
| §4.10.1 | [Actual Borel three-sort transition](preserved-codex/4101-three-sort-stage-borel/README.md) | Exact actual transition with genuine top and middle roster targets. |
| §4.10.1 | [Actual original third-positive-prefix Borel range map](preserved-codex/4101-third-prefix-range/README.md) | Actual RangeInto at the third positive original cut: one Borel graph, preserve and reflect, no whole. |
| §10.7.7 | [Actual ordered stem-bank side pairing](preserved-codex/1077-caprace-ordered-bank/README.md) | Original two noncrossing matchings and unique bounded odd mate path; no disk, hyperbolicity or whole. |
| §16.4.10 | [Actual factor-window products and canonical block cuts](preserved-codex/16410-doucha-factor-window/README.md) | Internal signed factor scan and actual canonical colour-change cuts, before block compression. |
| §16.4.10 | [Actual contiguous factor-block compression](preserved-codex/16410-doucha-factor-compression/README.md) | True alternating compression of the original tagged product before base return. |
| §8.9.1 | [Uniform selection at one actual fixed prefix](preserved-codex/891-fixed-prefix-uniform/README.md) | One fixed length gives the native ManyThin and bank-witness conclusion across every Fair avoidance event; no branch exclusion or whole. |
| §4.10.1 | [Borel rank-two letter profiles](preserved-codex/4101-third-digit-borel/README.md) | Actual original-basis rank-two three-valued profile. |
| §4.10.1 | [Exact numeric third-cut lookup addresses](preserved-codex/4101-third-address-arithmetic/README.md) | Actual internal finite trace computes exact lookup address. |
| §4.10.1 | [Borel rank-two shared-table edge](preserved-codex/4101-third-edge/README.md) | Exact original-basis Borel rank-two table edge. |
| §4.10.1 | [Three-frontier stage normal form](preserved-codex/4101-three-sort-normal/README.md) | Exact decomposition of the existing three-frontier stage. |
| §4.10.1 | [Borel evaluation of three-sort candidate rows](preserved-codex/4101-three-sort-row-borel/README.md) | Actual founded original-basis row evaluator. |
| §11.12.2 | [Actual same-model binary dyadic pushforward](preserved-codex/11122-binary-dyadic-pushforward/README.md) | Literal signed real evaluation and dyadic pushforward law; no old agreement/thinning or whole. |
| §4.10.1 | [Actual founded Borel equality of all tagged rank-two symbols](preserved-codex/4101-third-symbol-borel/README.md) | Actual tagged rank-two Borel symbol equality; range remains. |
| §4.10.1 | [Actual founded Borel validity and equality of original top records](preserved-codex/4101-third-record-borel/README.md) | Actual original-record equality and validity; no third-cut range. |
| §4.10.1 | [Actual common raw rank-two carrier for two semantic record banks](preserved-codex/4101-third-merge/README.md) | Actual common-carrier record merge, not a global range theorem. |
| §4.10.1 | [Actual cross-source middle and upper separation](preserved-codex/4101-third-separation/README.md) | Actual middle value equivalence and top separation; no Borel third-cut graph. |
| §4.10.1 | [Actual rank-two cross-output semantic kernel](preserved-codex/4101-third-kernel/README.md) | Actual complete chosen upper mask equivalence; not the Borel map. |
| §4.10.1 | [Actual preservation and reflection of the literal third-prefix meet](preserved-codex/4101-third-equivalence/README.md) | Actual complete physical third-prefix equivalence; Borel map remains. |
| §16.4.10 | [Actual marked alternating product outside the base](preserved-codex/16410-doucha-alternating-product/README.md) | Constructs the original internal roster and proves nonidentity on fixed signed charts; no generic amalgam or host. |
| §4.10.1 | [Actual complete diagonal physical rosters](preserved-codex/4101-three-sort-roster/README.md) | Actual complete original rosters and prefix readback; not the range theorem. |
| §4.10.1 | [Complete actual three-sort physical point with both masks](preserved-codex/4101-three-sort-point/README.md) | Complete individual physical point with both masks; not the global third-cut map. |
| §4.10.1 | [Actual cross-source semantic middle agreement](preserved-codex/4101-middle-extensional/README.md) | Actual cross-source middle identity; no third-cut map. |
| §4.10.1 | [Actual cross-source third lookup agrees on equal semantic records](preserved-codex/4101-top-extensional/README.md) | Exact cross-source top-edge address equality, not the third map. |
| §16.4.10 | [Actual signed-word base-image criterion](preserved-codex/16410-doucha-base-image/README.md) | Same-word membership iff all graph values lie in base signed alphabet; no metric or whole. |
| §16.4.10 | [Actual signed two-word exterior mark preservation](preserved-codex/16410-doucha-marked-product/README.md) | Original maximal trace preserves distinct exterior marks; no alternating amalgam or metric host. |
| §16.3.6 | [Exponent-three binary tensor on the original successive product](preserved-codex/1636-bounded-ternary-tensor/README.md) | Actual named T₂[3] host, minimum one and F₂ separation; no mixed/unrestricted tensors or whole. |
| §10.7.7 | [Actual raw seam tree and upstairs contour](preserved-codex/1077-caprace-raw-seam-tree/README.md) | Original ordered mates and raw cyclic corner structure; no welding, hyperbolicity or whole. |
| §4.10.1 | [Actual numbered three-frontier transition predicate](preserved-codex/4101-three-sort-stage/README.md) | Actual numbered internal states and transition code; not a Borel range. |
| §4.10.1 | [Actual internal least three-sort run](preserved-codex/4101-three-sort-run/README.md) | Genuine internally chosen all-stage least run; no fused range. |
| §4.10.1 | [Actual original physical three-sort diagonal limit](preserved-codex/4101-three-sort-limit/README.md) | Actual signed diagonal limit in the original Core; no third-cut range map. |
| §8.9.1 | [Canonical Borel nullity gives actual native avoidance](preserved-codex/891-null-borel-native/README.md) | Same canonical μ and AD imply the literal IU881.Fair avoidance; no branch elimination or whole. |
| §16.4.10 | [Actual paired rational-cut budget graphs](preserved-codex/16410-doucha-paired-budget/README.md) | Literal finite model columns and old/mixed graph inclusions; no metric/host or whole. |
| §4.10.1 | [Actual joint dense stage and total top roster](preserved-codex/4101-three-sort-joint-stage/README.md) | Checked joint dense stage and top roster; no third-cut range. |
| Appendix A.2.1 | [Actual physical separation at depth two](preserved-codex/a21-physical-join/README.md) | Exact physical apartness for distinct original pairs with both crop estimates; no variable rank, Q6, or whole. |
| §4.10.1 | [Actual finite coverage of three original physical frontiers](preserved-codex/4101-three-sort-coverage/README.md) | Actual all-three finite coverage; no limit, Borel or third RangeInto. |
| §4.10.1 | [Actual finite numerical residual for the three-sort step](preserved-codex/4101-three-sort-numeric-script/README.md) | Actual numeric signed residual and physical readback; no least run or third-cut map. |
| §4.10.1 | [Actual next dense Core step with three fixed frontiers](preserved-codex/4101-three-sort-open-step/README.md) | Actual next dense Core step; no three-sort fusion or third RangeInto. |
| §4.10.1 | [Actual signed raw rows from three legal frontiers](preserved-codex/4101-three-sort-rows/README.md) | Actual compatible signed row; no third-cut RangeInto. |
| §4.10.1 | [Actual three-sort patch of the original raw carrier](preserved-codex/4101-three-sort-physical/README.md) | Actual three-sort raw patch; no dense map. |
| §4.10.1 | [Actual original three-sort finite rectangle extension](preserved-codex/4101-three-sort-rectangle/README.md) | Actual compatible three-sort finite extension; not the third-cut map. |
| Appendix A.2.1 | [Actual projected matching and separation](preserved-codex/a21-projected-separation/README.md) | Genuine projected bounds for the original depth-two labels; no physical assembly, Q6, or whole. |
| §4.10.1 | [Actual middle packed-record identification](preserved-codex/4101-middle-label/README.md) | Exact original middle-record identification. |
| §4.10.1 | [One actual top vertex with prescribed edge bits](preserved-codex/4101-third-top-placement/README.md) | One actual top placement arm; not the third map or whole. |
| §4.10.1 | [Exact mixed lookup for lower and upper incidence](preserved-codex/4101-mixed-lookup/README.md) | Exact mixed incidence lookup; not a range map. |
| §4.10.1 | [Actual middle vertex realizing all finite below and above demands](preserved-codex/4101-middle-placement/README.md) | Actual mixed middle placement; no third-cut Borel range. |
