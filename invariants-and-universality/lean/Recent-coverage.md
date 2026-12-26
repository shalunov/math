# Partial formalization: new checked results

The statement references below use the [published manuscript](https://github.com/shalunov/math/blob/main/invariants-and-universality/Invariants-and-Universality.pdf). The theorem labels and statements in this batch are unchanged from the source revision used for formalization. This is partial coverage, not a proof of every result in a listed section. Each row uses stock Lean 4.35.0 and pinned Mathlib with no nonstandard axioms. This is local Lean verification, not a hosted Palomar verdict.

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
| 8.6.1 | [IUPrintedFiniteMarginals861Exact](verified/post-halfway/IUPrintedFiniteMarginals861Exact.lean) | Under the stated determinacy and marginal-representation hypotheses, the actual countable product induces an ultrafilter on sequences of Turing degrees, with the prescribed ordered finite initial marginals; any ultrafilter with those marginals is equal to it. |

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
| 9.2.2 | [IU922](preserved-codex/922/src/IU922.lean), [verification](preserved-codex/922/README.md) | One fixed nonsmooth lightface Δ¹₁ equivalence and recursively closed invariant nonsmooth set, with an invariant effective selector constant there for each of the three printed alternatives |
| 9.2.4 | [IU924](preserved-codex/924/src/IU924.lean#L893-L898), [verification](preserved-codex/924/README.md) | The fixed original closed example has exactly the row relation's Borel degree; one embedding preserves all prime comparisons. All Borel coarsenings retain singleton classes outside the closed domain, admit effective invariant selection on qualifying fields, and preserve lightface complexity when applicable, including the input-varying alternatives for fixed uniformly hyperarithmetic law sequences |
| 6.3.3 | [Rectangles](preserved-codex/633/src/IU633Rectangles.lean), [full interval arm](preserved-codex/633/check/Crosswalk.lean) | Internal arbitrary-model AD proof of countably many full rectangles, a single rectangle at uncountable cofinality, and a common full section in every occupied bounded interval |
| 8.11.2 | [IU8112ContentOfDegree](preserved-codex/8112/src/IU8112ContentOfDegree.lean), [verification](preserved-codex/8112/README.md) | Exact content dichotomy for every degree at every oracle above the zero jump; in the positive case ordinary random representatives exist and all of them are relative Schnorr random |
| 8.4.3 | [Endpoint843](preserved-codex/843-internal/Endpoint843.lean#L99-L105), [verification](preserved-codex/843-internal/README.md) | In arbitrary internal ZF+AD models, on every subspace and continuous Baire-valued map, one internal eventual bound has a failure set with null quotient image under the original fair open-square no-hit hypothesis |
| 8.4.4 | [IU844PosPart](preserved-codex/844-internal/src/IU844PosPart.lean), [verification](preserved-codex/844-internal/README.md) | In arbitrary internal ZF+AD models with the fixed fair Cantor law, a countable-class quotient law vanishing on raw-zero sets has a nonzero dominated part with an internal Borel probability representative |
| 8.4.5 | [The zero–one case](preserved-codex/845-zero-one/src/IU845ZeroOne.lean#L76-L87), [verification](preserved-codex/845-zero-one/README.md) | In arbitrary internal ZF+AD membership models, each quotient ultrafilter is countably complete and gives a probability; representation is equivalent both to the printed fair-section commutation on every internal relation and to zero expected hit mass for every permitted test |
| 13.1.2 | [IUAnalyticJumps](transport/IUAnalyticJumps.lean#L104-L130), [verification](preserved-codex/1312/README.md) | A fixed answer for each analytic quota system on a single copy exists exactly when every joint Borel homomorphism has a full-degree fiber; the ordinal jump criterion uses the sharp bad-cut threshold and the printed nonreduction orientation |

## Checked proof components (not complete numbered results)

These modules are published separately from the complete numbered results. They do not change the numbered coverage count. See the [verification and dependency summary](verified/components/README.md).

| Printed context | Lean source | Checked scope |
| --- | --- | --- |
| §3.1.1 | [Actual least finite support](preserved-codex/311-native-finite-symbols/src/IU311ActualSupport.lean) · [Complete ordinary ZFC reading](preserved-codex/311-native-finite-symbols/src/IU311LiteralOrdinary.lean) | One ordinary copy, with literal least finite support, infinitely many output labels per finite block, actual Borel Boolean cells, literal nullary lists and arbitrary-universe ordinal tests. The separate internal ZF+AD theorem is not claimed. [Original receipts](preserved-codex/311-native-finite-symbols/ORDINARY-SUPPORT-AND-ASSEMBLY.md) |
| §§8.6.1–8.6.2 | [Actual cut arithmetic and countably subadditive open content](preserved-codex/862-native-absorption/src/IU862NativeRationalCountableOpen.lean) | Internal +/× remove the earlier abstract scalar assumptions; the physical outer-law candidate extends the clopen product and is countably subadditive on open covers. Arbitrary-subset outer subadditivity, Carathéodory/Borel extension and full product laws remain. [Original direct term receipts](preserved-codex/862-native-absorption/RATIONAL-OUTER-CANDIDATE.md) |
| §3.1.1 | [Actual internal marked base and hits](preserved-codex/311-internal-conditional/src/IU311MarkedHit.lean) | Gives two actual CategoryRules premises via the genuine same-model dense fusion and marked-board AD result. The third rule and full internal theorem remain. [Original receipts](preserved-codex/311-internal-conditional/INTERNAL-MARKED-BASE-AND-HIT.md) |
| §3.1.1 | [Actual marked-board Baire property and selection from AD](preserved-codex/311-internal-conditional/src/IU311MarkedBP.lean) | Internal same-model AD supplies the marked Baire property on internally numbered boards, local selection and the streams receiver. Does not establish the full arbitrary-model theorem. [Original receipts](preserved-codex/311-internal-conditional/INTERNAL-MARKED-BP.md) |
| §4.10.2 | [Actual raw Basic presentation](preserved-codex/4102-native-descent/src/IU4102ActualRawBasic.lean) | Literal internal `IU4101.Basic` for the actual full raw X/P_a with genuine coordinate cylinders and every prefix cut. The separate Q_a transport, interval theorem and AD canonizer are not implied. [Original receipts](preserved-codex/4102-native-descent/ACTUAL-RAW-BASIC.md) |
| §16.4.10 | [Internal normal cube basis](preserved-codex/16410-native-quotient-truth/SINCubeBasis16410.lean#L193) | Actual same-model ω-indexed invariant neighborhood basis with successor cube estimates on the given metrizable SIN group. Numerical metric, GCH host and central omission still open. [Original receipts](preserved-codex/16410-native-quotient-truth/SIN-CUBE-BASIS.md) |
| §16.4.10 | [Actual Cohen extension realization and forcing construction](preserved-codex/16410-native-quotient-truth/CohenConcreteExtension16410.lean#L17) | Exact original `ExtensionRealization` and `ForcingConstruction` for the constructed same-filter extension, with the original preservation, cofinality and continuum conclusions. The independent GCH preparation, metric/SIN input and central omission still remain for the full printed theorem. [Original receipts](preserved-codex/16410-native-quotient-truth/EXTENSION-REALIZATION.md) |
| §4.10.2 | [Actual internal addressed universe](preserved-codex/4102-native-descent/src/IU4102ActualAddressUniverse.lean) | Constructs the actual spaced ladders, raw layout, evaluator, all prefix comparisons and raw X/P_a from the stated internal assumptions, without a supplied layout. Identification with Q_a, interval bounds/attainment, and the AD canonizer remain. [Original receipts](preserved-codex/4102-native-descent/ACTUAL-ADDRESS-UNIVERSE.md) |
| §4.10.2 | [Uniform internal lifts](preserved-codex/4102-native-descent/src/IU4102UniformCodeLift.lean) · [Evaluated raw quotient](preserved-codex/4102-native-descent/src/IU4102EvaluatedRawQuotient.lean) · [Physical word banks](preserved-codex/4102-native-descent/src/IU4102PhysicalWordBank.lean) | One uniform internal rank-address graph, complete evaluation on a supplied layout, and physical word/parent banks and exact raw quotient on the supplied spaced ladder. No arbitrary ladder construction, canonical top-quotient identification, interval geometry or AD canonizer. [Receipts](preserved-codex/4102-native-descent/UNIFORM-EVALUATED-AND-PHYSICAL-ADDENDA.md) |
| §16.4.10 | [Actual quotient Choice](preserved-codex/16410-native-quotient-truth/CohenQuotientChoice16410.lean) · [Concrete Cohen extension from the ground cover](preserved-codex/16410-native-quotient-truth/CohenConcreteCardinals16410.lean#L224) | Literal same-filter Choice, ground ccc and countable fibres imply all three fixed cardinal specifications, yielding ZFC, the original GenericPair and relation names on the actual quotient from the existing ground `TransitiveCover` alone. The whole monograph theorem still needs the GCH/metric/SIN/omission results. [Original receipts](preserved-codex/16410-native-quotient-truth/CARDINALS.md) |
| §§8.6.1–8.6.2 | [Projective grid product](preserved-codex/862-native-absorption/src/IU862NativeProductGridBank.lean) · [Internal clopen premeasure](preserved-codex/862-native-absorption/src/IU862NativeClopenCuts.lean) | Genuine projective cylinder values and clopen depth-invariant premeasure, compact finite subcovers and forced open and compact-section limits for a genuine continuous same-model extension. No countably additive Borel extension, full internal Fubini or numbered proof. [Original direct term receipts](preserved-codex/862-native-absorption/CLOPEN-PREMEASURE.md) |
| §3.1.1 | [Keyed finite marked crossing](preserved-codex/311-native-finite-symbols/src/IU311MarkingCoordinates.lean) · [One bank for all fixed crossing tests](preserved-codex/311-native-finite-symbols/src/IU311CrossBank.lean) | Two actual chart tests with prescribed finite shared slots, then one ordinary bank for every test in the countable family. No raw least-support, full free blocks or internal ZF+AD. [Receipts](preserved-codex/311-native-finite-symbols/KEYED-CROSSING-ON-ONE-BANK.md) |
| §16.4.10 | [Internal name valuation]( preserved-codex/16410-native-quotient-truth/CohenLiteralVal16410.lean) · [Concrete carrier](preserved-codex/16410-native-quotient-truth/CohenQuotientCarrier16410.lean) | Actual original `Sets.Val` generation on the concrete same-filter quotient. The exact `GenericPair` still takes the remaining ZFC laws for that carrier; no abstract transport, assumed valuation or whole theorem. [Receipts](preserved-codex/16410-native-quotient-truth/VALUATION.md) |
| §8.6.1 | [Compact-section measure and positive bank](preserved-codex/862-native-absorption/src/IU862NativePositiveSections.lean) | Genuine internal fixed-prefix compact sections and local fullness from the specified same-model finite-grid, measure/integral continuity and positive-section APIs. Those APIs for arbitrary represented product laws and represented-law zero–one remain unproved. [Original direct term receipts](preserved-codex/862-native-absorption/COMPACT-SECTION-MEASURE.md) |
| §3.1.1 | [Borel repeated finite-support symbols](preserved-codex/311-native-finite-symbols/src/IU311RepeatedSymbols.lean) | Exact repeat-symbol embedding with preserved shapes and infinitely many independent symbols per finite mark, including the empty mark. It does not establish infinitely many actual list labels or the global least-support/free-block theorem. [Original receipts](preserved-codex/311-native-finite-symbols/receipts/repeated-symbols-binding.tsv) |
| §16.4.10 | [Ground rank stages](preserved-codex/16410-native-quotient-truth/GroundRankStages16410.lean) · [Collection and Replacement](preserved-codex/16410-native-quotient-truth/CohenQuotientReplacement16410.lean) | Strong Collection and literal functional Replacement for every membership formula and parameter assignment on the same actual Cohen quotient and filter, using the existing independent `TransitiveCover`. No quotient Choice, full model/Val realization, cardinal presentation or whole theorem. [Receipts](preserved-codex/16410-native-quotient-truth/REPLACEMENT.md) |
| §3.1.1 / §3.2.1 | [Literal ordinal copy](preserved-codex/311-native-finite-symbols/src/IU311OrdinalDock.lean#L16) · [Same-shape completions](preserved-codex/311-native-finite-symbols/src/IU311ShapeExtension.lean#L159) | The ordinary Borel bank supplies `IU321.OrdinalCopy.{0,0}`. The separate geometric proof preserves finite marks with exact intersection. No global least supports, free blocks or internal ZF+AD. [Receipts](preserved-codex/311-native-finite-symbols/ORDINAL-DOCK-AND-SHAPE-COMPLETIONS.md) |
| §4.10.2 | [Lower-to-upper code lifts](preserved-codex/4102-native-descent/src/IU4102CodeLift.lean) · [Actual height-one interval geometry](preserved-codex/4102-native-descent/src/IU4102HeightOneActual.lean) | Uses genuinely internal rank tags and earlier-parent code lifts; proves the interval upper and sharp witnesses at literal height one without auxiliary geometry. Arbitrary-height addressed geometry and AD canonization remain. [Receipts](preserved-codex/4102-native-descent/ADDRESSED-CODES-AND-HEIGHT-ONE.md) |
| §8.6.1 | [Actual raw compact-prefix uniqueness interface](preserved-codex/862-native-absorption/src/IU862NativeRawCover.lean) | Internal witness enumeration for one given tuple, literal raw-test equivalence and finite-prefix cover/uniqueness under genuine positive compact sections. Arbitrary independent representing-product law, compact approximation, local section Fubini and zero–one still needed. [Original direct term receipts](preserved-codex/862-native-absorption/RAW-COMPACT-PREFIX.md) |
| §3.1.1 | [Conditional crossing](preserved-codex/311-native-finite-symbols/src/IU311NativeCross.lean) · [Actual finite capture](preserved-codex/311-native-finite-symbols/src/IU311CategoryDock.lean) · [One simultaneous bank](preserved-codex/311-native-finite-symbols/src/IU311SameBankWitness.lean) | One ordinary actual bank for the countable ordinal and residual finite tests, common Cantor omission and intrinsic per-occurrence finite capture from the nominal §2.1.1 sections. Separate KU crossing retains its shared-section conditions. No global least supports, free blocks or internal ZF+AD. [Receipts](preserved-codex/311-native-finite-symbols/SAME-BANK-FINITE-CAPTURE.md) |
| §16.4.10 | [Power Set](preserved-codex/16410-native-quotient-truth/CohenQuotientPowerSet16410.lean) · [Foundation](preserved-codex/16410-native-quotient-truth/CohenQuotientFoundation16410.lean) · [Generic object](preserved-codex/16410-native-quotient-truth/CohenGenericObject16410.lean) · [Infinity](preserved-codex/16410-native-quotient-truth/CohenQuotientInfinity16410.lean) | Actual sets and three literal axioms for the same supplied ordinary Cohen filter and quotient, with independent `TransitiveCover` (the public transitive-hull theorem is not co-compiled here). The generic-object join still takes full quotient ZFC realization, compatible membership interpretation and original internal `Val` generation as inputs. No full theorem. |
| §4.10.2 | [Stage occupancy and row monotonicity](preserved-codex/4102-native-descent/src/IU4102Occupied.lean) · [Unique tower on the fixed ladder](preserved-codex/4102-native-descent/src/IU4102TowerUnique.lean) | Actual internal stage codes, the literal `IU4103.rowMono` input, and uniqueness of all three tower graphs in the same model. No addressed geometry, interval attainment or AD canonization. [Receipts](preserved-codex/4102-native-descent/TOWER-OCCUPANCY-AND-UNIQUENESS.md) |
| §8.6.2 | [Internal countable iteration](preserved-codex/862-native-absorption/src/IU862NativeIterationMarginal.lean) | Actual internal graph recursion and full countable pushforward; all internal-length ordered finite marginals agree under exact per-factor pushforward and uniform section hypotheses. No identification with an independent arbitrary represented law, self-commutation or translated-power theorem. [Original direct term receipts](preserved-codex/862-native-absorption/COUNTABLE-ITERATION.md) |
| §8.6.1 | [Internal compact-prefix uniqueness receiver](preserved-codex/862-native-absorption/src/IU862NativeGoodPrefixes.lean) | Actual same-model AD gives countable completeness; supplied numerical good-prefix codes with next-factor fullness and closed readback give finite-marginal uniqueness. The positive compact section and arbitrary represented-law zero–one inputs are not constructed here. [Original direct term receipts](preserved-codex/862-native-absorption/PREFIX-UNIQUENESS.md) |
| §2.2.5 | [Internal matching and weights](preserved-codex/225-internal-weights/src/IU225Numbers.lean), [finite allocation](preserved-codex/225-internal-weights/src/IU225Allocate.lean) | Checked internal combinatorial equivalence, allocation, principal residual and orbit receiver. The numeric statement still requires same-carrier Marginal, PrincipalExtraction and ProductTransport. [Verification](preserved-codex/225-internal-weights/README.md) |
| §4.10.3 | [Ordinal optimization and internal AD](preserved-codex/4103-ordinal-ad/IU4103Join.lean) | Corrected ordinal optimizer and countability of internally well-orderable sets of reals from AD. The conditional join needs rowMono and actual PrefixGeometry on the §4.10.2 tower. [Verification](preserved-codex/4103-ordinal-ad/DELTA.md) |
| §8.8.1 | [Martin outer-factor reduction](preserved-codex/881-internal/src/IU881Reduction.lean) | Exact internal product law, leading dominance and partial rigidity; remaining actual same-model §8.7.2 matching and lift, internal Fubini, and one-row slice. [Verification](preserved-codex/881-internal/README.md) |
| §8.8.4 | [Internal fixed-depth readout code and uniform bank](preserved-codex/884-native-coded-readout/src/IU884NativeCodedReadout.lean#L417) | Compiles the exact public selector's fixed-depth bit readout to genuine internal Borel codes and an omega-indexed code graph in the same membership model. It does not construct the original Lift, MeasureSelector, fair law, or essential constancy. [Native verification](preserved-codex/884-native-coded-readout/README.md) |
| §8.4.5 | [Internal ratio law and covered null interchange](preserved-codex/845-internal/src/IU845RatioLaw.lean#L53) · [Completed product under a cover](preserved-codex/845-internal/src/IU845ProductHull.lean#L137) | Checked internal normalization and countable additivity, and a single exception for covered null sections. Arbitrary `ErrorCoverGoal` and same-model `Receiver844` remain open. [Verification](preserved-codex/845-internal/README.md) |
| §3.2.4 | [Ordinary sharp multiplicity receiver](preserved-codex/324-conditional/src/SharpMultiplicities.lean) · [Internal intersection preservation](preserved-codex/324-conditional/src/Internal324.lean) | Ordinary receiver uses ColorCopy, UnaryFree, CountBound, CountExtremal and InitialValues; internal thinning uses PriorUnary and does not give the full upper bound or sharpness. [Verification](preserved-codex/324-conditional/README.md) |
| §8.5.1 | [Internal representation reduction](preserved-codex/851-internal-reduction/src/IU851Interface.lean) | Equivalence with the exact binary-law ZeroOneClause on the same carrier; commutation iff representation on every countable fiber remains to be proved. [Verification](preserved-codex/851-internal-reduction/README.md) |
| §8.8.2 | [Strict ordered products under supplied laws](preserved-codex/882-internal/src/IU882Transfer.lean) | Internal Martin, no-smoothness, interleaving and strictness receivers checked; actual CJMST ultrafilter, continuous reduction and category/random Fubini still required. [Verification](preserved-codex/882-internal/README.md) |
| §10.8.4 | [Conditional same-ground reverse inclusion](preserved-codex/1084-bridge/src/IU1084Bridge.lean) | The comparison of weak reduction, Borel reduction and reverse inclusion is checked on the actual stage relations under UpdatedNullSections and OldProduct; those two poset providers remain open. [Verification](preserved-codex/1084-bridge/README.md) |
| §A.3.1 | [IUAppendixA31RelativeRedraw](verified/components/IUAppendixA31RelativeRedraw.lean) | Finite redraw in a given straightened local chart; no arbitrary straightening or iteration. |
| §10.7.7 | [Conditional group construction and both nonuniversality obstructions](preserved-codex/1077-conditional/src/IU1077Boundary.lean#L37) · [IU1077FiniteKernelCountability](verified/components/IU1077FiniteKernelCountability.lean) · [Actual Caprace property (T) and provider reductions](preserved-codex/1077-property-t/src/IU1077CapProperty.lean) | The constructed finitely generated countable group satisfies both printed nonuniversality clauses from the genuine group inputs. `IU1077.MonsterExists` and `IU1077.KazhdanExists` are the two remaining existence inputs; neither is supplied. [Verification](preserved-codex/1077-conditional/README.md) Checks the Caprace presented group and its specified finite-index kernel with property (T), and algebraic reductions and protection. The required infinite simple quasi-finite group constructions still need graded monster cancellation or the hyperbolic quotient and finite subgroup control; neither `MonsterExists` nor `KazhdanExists` follows here. [Verification](preserved-codex/1077-property-t/receipts/Audit1077Providers.compile) |
| §8.2.1 | [Both local selections in transitive membership models](preserved-codex/821-transitive/src/L821Final.lean#L36-L46) · [Standalone measure result](preserved-codex/821-transitive/src/L821Measure.lean#L31-L55) · [Ordinary Borel-game component](verified/components/IUPrintedLocalSelectionBorelGames821.lean) | Internal Borel selectors and exact conull and comeager domain certificates for every internally typed total real relation, in each supplied transitive model of the stated ZF fragment plus internal AD. No interpretation for arbitrary models is claimed. [Original verification](preserved-codex/821-transitive/README.md) |
| §13.B.1 | [IU13BTwoWadgeFinish](verified/components/IU13BTwoWadgeFinish.lean) · [One-step forcing and graph-test infrastructure](preserved-codex/13b1-scoped-forcing/src/IU13BNames.lean) | Same-stage Borel conclusion from two supplied winning strategies and the stated nonreduction conditions. Checks the first assignment order, no-new-real result, master generic and single-stage reading under the supplied ground fragment. Absolute stem numbering and membership of the second poset, genuine iteration, large-cardinal preservation and relative consistency remain. [Verification](preserved-codex/13b1-scoped-forcing/logs/kernel.log) |
| §A.1.1 | [IUGHClosedDominationA11](verified/components/IUGHClosedDominationA11.lean) | Borel eventual-domination sections for closed families and restriction of the profile coloring. |
| §8.2.3 | [Eventual membership in ideals in transitive models](preserved-codex/823-transitive/src/IU823Final.lean#L12-L36) | The printed cone conclusion for every internally coded assignment in each supplied transitive set model of the stated ZF fragment plus internal AD. No ambient determinacy or interpretation for arbitrary models is asserted. This independent transitive result is separate from the [complete arbitrary-model proof](preserved-codex/823/src/IU823Scope.lean#L12-L35). [Verification](preserved-codex/823-transitive/README.md) |
| §8.4.3 | [Earlier ordinary full-class bounding](preserved-codex/843-scoped/src/IU843.lean#L91-L100) | The independent ordinary counterpart and local-game transport remain unchanged. The chapter's [actual arbitrary-model result](preserved-codex/843-internal/Endpoint843.lean#L99-L105) is now checked separately. [Earlier verification](preserved-codex/843-scoped/README.md) |
| §8.6.2 | [Internal binary absorption](preserved-codex/862-native-absorption/src/IU862NativeAbsorption.lean#L339-L346); [Internal enumeration avoidance](preserved-codex/862-native-absorption/src/IU862NativeAvoidance.lean#L184); [Actual AD reverse-order strictness](preserved-codex/862-native-absorption/src/IU862NativeNoFree.lean#L287) | Actual ordered product, projections and binary equivalence under supplied `UniformSections` and `AvoidsEnumerations`. No source of these hypotheses from AD, countable product, or translated-power clause. [Original checks](preserved-codex/862-native-absorption/README.md) The [continuation](preserved-codex/862-native-absorption/INTERNAL-OMEGA-AVOIDANCE.md) derives `AvoidsEnumerations` from literal point-freeness and `NoFreeOmega`, not from AD alone. The [new proof](preserved-codex/862-native-absorption/NO-FREE-OMEGA-AND-REVERSE-STRICT.md) derives `NoFreeOmega` from same-model AD and proves the entire printed reverse-order clause for every nonprincipal factor; the forward UniformSections and countable-product clauses remain. |
| §8.6.3 | [Internal reduction for inverse fibers](preserved-codex/863-internal/src/IU863Reduction.lean#L34-L59) | Checked reduction in arbitrary membership models to a moving-section obstruction under the original dyadic law or a finite unordered slice obstruction. The common-base stability for both the off-graph and restricted-range tests, and the finite-slice conclusion, remain open. [Original verification](preserved-codex/863-internal/README.md) |
| §9.2.1 | [Effective basis](preserved-codex/921-scoped/src/IU921Basis.lean#L69) · [Typical constant selection from compact labels](preserved-codex/921-scoped/src/IU921TypicalConstantSelection.lean#L52-L67) | An arbitrary nonempty lightface Δ¹₁ σ-compact set of Baire space has a hyperarithmetic point. The simultaneous selector and separate Haar/category conclusions are checked from the common compact-label interface; the Borel-field-to-label producer is not supplied. [Verification](preserved-codex/921-scoped/README.md) |
| §8.4.1 | [IUPrintedMeasuredTestCapacity841](verified/components/IUPrintedMeasuredTestCapacity841.lean) | Localized common measured capacity; no claim about all printed extrema. |
| §13.B.2 | [IU13BBoundedRealBank](verified/components/IU13BBoundedRealBank.lean) | Bounded initial-stage representation for the supplied regular-open name. |
| §17.10.1 | [LocallyCompactLower](verified/components/LocallyCompactLower.lean) | Separable locally compact lower bound, via a wreath product alternative to the printed proof; no upper bound. |
| §15.12.1 | [IU15121CanonicalCategoricity](verified/components/IU15121CanonicalCategoricity.lean) | Countable categoricity and nontrivial countably infinite existence for the two original canonical theories; not the host minima assembly. |
| §A.1.1 | [IUGHForestBandsA11](verified/components/IUGHForestBandsA11.lean) | Printed ambient diameter bound for monochromatic forest components; explicitly corrected whole-ball variants. |
| §A.1.1 | [IUGHForestBandsA11Countable](verified/components/IUGHForestBandsA11Countable.lean) | Countable standard Borel specialization of the forest bands. |
| §15.12.6 | [Group-theoretic proof package](verified/components/15126/README.md) | Uniform finite subdirectly irreducible bound and finite-group Sylow characterization; not the arbitrary-variety host-minimum receiver. |
| §16.3.7 | [IU1637Cohen](verified/components/IU1637Cohen.lean) | Generalized Cohen conditions, coordinate restriction and refinement lifting, opposite-bit decisions, and support bounds for the checked host and probe names. No cardinal preservation or forcing-extension transfer. |
| §17.7.2 | [New checked component](preserved-codex/1772-ground/IU1772Genuine.lean#L80) · [All five minima over arbitrary Boolean names](preserved-codex/1772-internal/IU1772Internal.lean#L71) · [Prescribed local failures in Boolean-name semantics](preserved-codex/1772-scoped/IU1772Complete.lean#L43-L52) · [Relative internal membership interpretation](preserved-codex/1772-relative/IU1772Relative.lean) | Represented-domain truth and obstruction to the unchanged ambient power bank are checked on the original product at a supplied generic. The actual internal ground scale, arithmetic and name families remain open. [Verification](preserved-codex/1772-ground/README.md) The existing product is interpreted with the new internally coded graph families and displays. The actual internal ground scale and locked-factor decomposition, forcing the whole display, and ordinary-model existence remain open. [Verification](preserved-codex/1772-relative/logs/endpoint.txt) |
| §17.9.4 | [Face-table minima in generic quotients of ground fragments](preserved-codex/1794-generic/src/IUPrintedMissingFaceTables1794.lean#L146) · [Missing face tables in Boolean-name semantics](preserved-codex/1794-scoped/src/FaceApplications1794.lean#L61) · [Internal face minima in supplied transitive interpretations](preserved-codex/1794-internal-arrays/src/IUInternalMissingFaces1794.lean) | The two printed branches are checked on actual generic quotients of suitable ground fragments, for all finite arities at least two, with actual ground axes, tagged face projections, attained internal exact minima and the Cohen continuum specialization. This does not give full ZFC satisfaction, identify the quotient with an ambient transitive model or realize the ordinary `IU179.FaceNumbers` input for §17.9.5. [Verification](preserved-codex/1794-generic/README.md) The two face-table constructions and coded arrays are read in the specified generic-quotient interpretation. Establishing the full printed club-of-hulls quantification with independently specified same-extension identity remains open. [Verification](preserved-codex/1794-internal-arrays/receipts/results.tsv) |
| §17.9.5 | [Dependent arrays and countable-fragment obstruction](preserved-codex/1795-trace/src/TraceArrays1795.lean) · [Ordinary face omission and host comparison](preserved-codex/1795-ordinary/src/Assembly1795.lean#L75-L115) · [One guest omitted by the entire family](preserved-codex/1795-scoped/src/Printed1795.lean#L11) | Same-filter conditional adapter to ordinary face numbers and checked obstruction to arbitrary constant arrays on countable fragments. Full-extension array interpretation, the continuum identity, and the actual current size of the singular-branch ground bound are still needed. [Verification](preserved-codex/1795-trace/README.md) |
| §17.14.1 | [Original planar conversion and finite-packing receiver](preserved-codex/17141-scoped/PlanarBoundedHosts.lean#L25) | Checked finite-map conversion and the Ring Lemma. Used unchanged by the [whole §17.14.1 topological-drawing theorem](preserved-codex/17141/KoebeWork/Theorem17141.lean#L12-L19), which now supplies the actual packing and planarity translation. [Earlier verification](preserved-codex/17141-scoped/README.md) |
| §17.9.6(b) | [Positive Clarkson Banach host](preserved-codex/1796-banach/ClarksonBanachHost.lean#L871-L888) | One universal real Banach host under the printed positive cardinal hypothesis, by linear isometry. Does not prove the negative model, independence, or the group clauses. [Verification](preserved-codex/1796-banach/README.md) |
| §10.7.2 | [Conditional unary payload](preserved-codex/1072-payload/IU1072Payload.lean#L418-L480) | Actual finite-table evaluation, invariant Borel unary family and generic recovery conditional on the exact total-Borel `k = 1` specialization of [the checked §10.7.1 endpoint](preserved-codex/1071-corrected/IU1071Corrected.lean#L748-L797); this original donor is used by the [now-checked whole §10.7.2 join](preserved-codex/1072-actual/IU1072Actual.lean#L94-L96). [Verification](preserved-codex/1072-payload/README.md) |
| §2.2.3 | [ZFC graph coupling and raw product](preserved-codex/223-couplings/README.md) · [Conditional internal representative laws](preserved-codex/223-alternative-laws/alternative/src/AltCorollary.lean) | Ordinary chart and raw-product results are unchanged. The transitive-model common-lower and alternative-law proofs retain same-model probability, Borel accuracy, singleton support, splitting/Hahn, product transport, sampling and local lifts. [Verification](preserved-codex/223-alternative-laws/README.md) |
| §4.8.2 | [Original conditional high-targets assembly](preserved-codex/482-scoped/src/IU482HighTargets.lean#L38) | The prior checked conditional assembly is used unchanged by the [whole result](preserved-codex/482/src/IU482PrintedHighTargets.lean#L19-L20), which now supplies the actual harmonic nonclassification proof. [Earlier verification](preserved-codex/482-scoped/README.md) |
| §3.2.1 | [ZFC same-copy mixed equality and finite algebra](preserved-codex/321-scoped/README.md) · [Arbitrary-model finite algebra and ordinal-projection receiver](preserved-codex/321-internal-finite/src/CE321AD.lean) | Checked mixed equality from the exact `IU321.OrdinalCopy` input and finite-algebra equivalence/recovery from `CE.ColorCopy`. The §3.1.1 same-copy producer, nominal carrier connection and internal ZF+AD reading are not supplied. The actual internal classification and converse are checked relative to the same-model OrdinalProjection supplied after AD; no production of that common §3.1.1 ordinal copy or whole combined reading is claimed. [Verification](preserved-codex/321-internal-finite/receipt/audit.log) |
| §3.3.1 | [Fixed Scott-palette reader](preserved-codex/331-scott-palette/IU331ScottPalette.lean#L839-L855) | One classifier and bounded order for all finite arities; palette surjectivity on the concrete injective-list host. No all-copy surjectivity or prescribed ordinal factorization. [Verification](preserved-codex/331-scott-palette/README.md) |
| §16.3.4(b) | [Conditional model comparisons and Fσ realization](preserved-codex/1634-part-b/model/src/ModelLink1634.lean) | Checked the same-iteration Cohen comparisons and named real decoder with Fσ tests. The actual §16.3.5 `LockedBlock` producer and the §16.3.6 intermediate-model to realization interpretation are still required. [Verification](preserved-codex/1634-part-b/README.md) |
| §16.3.4(a) | [Four-face (M₃) decoder](preserved-codex/1634-part-a/src/M3Branch1634.lean#L71) | Checked actual Boolean-name (M₃), all four omitted-coordinate projections, cardinal preservation and the named decoder. Part (b) still needs the §16.3.5 `LockedBlock` producer and the §16.3.6 intermediate-model interpretation. [Verification](preserved-codex/1634-part-a/README.md) |
| §16.3.9 | [New checked component](preserved-codex/1639-named/src/NamedEntry1639.lean#L18) · [Conditional three-level group-variety calculation](preserved-codex/1639-scoped/src/Rows1639.lean#L42) · [All three named Cohen-completion minima](preserved-codex/1639-middle-minima/src/ThreeLevelsAdd1639.lean) | Actual signed preparation, first/third named minima, middle named lower bound and all three conditional ordinary minima are checked. The earlier package did not establish the middle upper bound. Same-extension signed-to-Cohen interpretation is still open. [Verification](preserved-codex/1639-named/README.md) The previously missing named middle upper bound is supplied: one, ℵ₃ and ℵ₄ on the same checked Cohen completion for both named host classes. Interpretation of the signed step in the same intermediate model and ordinary relative consistency remain. [Verification](preserved-codex/1639-middle-minima/receipts/checks.tsv) |
| §16.3.5 | [Original locked-row preparation and receiver](preserved-codex/1635-scoped/gate/IU1635Locked.lean#L63-L71) | The [whole §16.3.5 proof](preserved-codex/1635/IU1635Complete.lean#L11-L18) now supplies the exact `IU1635.CleanPairLemma` to the unchanged receiver. [Earlier verification](preserved-codex/1635-scoped/README.md) |
| §16.3.4 | [M₃ and the three named square outcomes](preserved-codex/1634-forcing/src/LMSW561634.lean#L60) | Under ground GCH, the exact §16.3.6 join supplies named positive Fσ, abstract-only and no-abstract-decoder endings with the stated arithmetic, plus M₃. The displayed external model or syntactic ZFC relative-consistency transfer is not established. [Verification](preserved-codex/1634-forcing/README.md) |
| §16.3.6 | [Successive forcing and common square decoder](preserved-codex/1636-successive/src/IU1636Successive.lean#L52-L97) · [Earlier positive-model receivers](preserved-codex/1636-receiver/src/IU1636Receivers.lean#L38-L56) · [Ordinary two-valued components](preserved-codex/1636-scoped/README.md) · [Named host rows in the successive product](preserved-codex/1636-internal-hosts/src/IU1636Internal.lean) | An actual second Boolean forcing over the original §16.3.5 locked-block stage yields the same named power, guessing and decoder statements. Interpreting all newly named hosts and guests in the extension and the relative-consistency transfer remain open. [Verification](preserved-codex/1636-successive/README.md) The original second forcing yields the zero-semigroup row with an external ℵ₃ minimum, finite-arity Borel factorization and Fσ tests. Remaining variety rows, universal tensor incidence and external consistency are not supplied. [Verification](preserved-codex/1636-internal-hosts/receipts/verification.log) |
| §6.2.2 | [Internal coded aggregation](preserved-codex/622-internal/IU622OrderedAggregate.lean#L18) · [Internal category and fusion](preserved-codex/622-category-fusion/IU622Cardinal.lean) | Internal Kuratowski–Ulam, Mycielski, joint omission, perfectness and conditional cardinal transfer. Well-ordered union on the same model (§6.1.1) and actual AD+ D/DP/DK product bijections (§6.2.1) remain. [Verification](preserved-codex/622-category-fusion/README.md) |
| §16.3.7 | [Boolean omission](preserved-codex/1637-omission/IU1637Omitted.lean#L40-L43) | Checked regular-open omission and Cohen lower bound. Used unchanged by the [whole §16.3.7 W-name normalization and coverage theorem](preserved-codex/1637-named/src/IU1637NamedOmitted.lean#L58-L81). [Exact receiver](preserved-codex/1637-omission/IU1637Interface.lean) · [Verification](preserved-codex/1637-omission/README.md) |
| §10.8.2 | [Earlier conditional reading of source reals](preserved-codex/1082-scoped/src/IU1082Client.lean) | This unchanged client is used by the [whole proof](preserved-codex/1082/src/IUFixed1082.lean#L135-L160), which derives its actual CTM inputs from the fixed finite conventional ZFC fragment. [Earlier verification](preserved-codex/1082-scoped/README.md) |
| §10.7.3 | [Conditional dichotomy](preserved-codex/1073-dichotomy/src/IU1073Dichotomy.lean#L15-L53) | Thin-versus-stable dichotomy, conditional on the [exact projection](preserved-codex/1073-dichotomy/src/IU1073Base.lean#L21-L32) of [the whole §10.7.2 theorem](preserved-codex/1072-actual/IU1072Actual.lean#L94-L96), which proves `IU1072Payload.Payload1072`. This original receiver is used by the [now-checked whole §10.7.3 join](preserved-codex/1073-actual/IU1073Actual.lean#L13-L35). [Verification](preserved-codex/1073-dichotomy/README.md) |
| §16.4.5 | [Earlier decoder spectrum and conditional assembly](preserved-codex/1645-scoped/src/JumpAPI1645.lean#L34) | These exact original components are used unchanged by the [whole §16.4.5 jump theorem](preserved-codex/1645/src/JumpComplete1645.lean#L29-L30), which now constructs `IU1645.AlgebraProducer κ` under ground GCH. [Earlier verification](preserved-codex/1645-scoped/README.md) |
| §16.4.10 | [Cohen-model preservation and contrast receiver](preserved-codex/16410-model/src/FixedResult16410.lean#L27) · [Earlier fixed-cardinal contrast and spectrum adapter](preserved-codex/16410-scoped/FixedCardinalConsistency.lean#L51); [Actual Cohen quotient truth](preserved-codex/16410-native-quotient-truth/CohenQuotientTruth16410.lean#L52-L92); [Ground check-name charts](preserved-codex/16410-native-quotient-truth/GroundCheckConstruction16410.lean#L258-L268); [Cohen check-chart coherence and bounded truth](preserved-codex/16410-native-quotient-truth/GroundBoundedTruth16410.lean#L34); [Literal Cohen-quotient Extensionality](preserved-codex/16410-native-quotient-truth/CohenQuotientExtensional16410.lean#L133); [Actual Union, Separation and same-filter truth](preserved-codex/16410-native-quotient-truth/UNION-SEPARATION.md) | The exact generated pair carries preservation, continuum and ordinary subset readings; the ambient fixed SIN result is checked. Relative GCH consistency, the actual `ExtensionRealization`, and the model-internal `MetricInputs` and `CentralOmission` remain open. [Verification](preserved-codex/16410-model/README.md) The [new quotient-truth component](preserved-codex/16410-native-quotient-truth/README.md) verifies same-filter satisfaction and the density criterion over countable grounds, not quotient ZFC or faithful ground inclusion. The [check-chart extension](preserved-codex/16410-native-quotient-truth/GROUND-CHECK.md) constructs the faithful downward membership embedding on each internal transitive ground set, not a whole extension model. The [new chart coherence](preserved-codex/16410-native-quotient-truth/GROUND-CHECK-GLOBAL.md) is unconditional for overlapping charts. The global embedding and bounded satisfaction still consume exact `TransitiveCover`; no quotient ZFC or whole transfer. [This component](preserved-codex/16410-native-quotient-truth/EXTENSIONALITY.md) obtains literal Extensionality in the same quotient under the exact independent `TransitiveCover` hypothesis, without claiming the separate donor was co-imported, full quotient ZFC, or the whole theorem. Union holds on the original quotient without TransitiveCover. Exact forcing semantics, arbitrary-formula Separation and the actual supplied ordinary filter's truth upgrade use `TransitiveCover`; the independently public producer is not co-compiled. No full quotient ZFC or extension transfer. |
| §16.4.11 | [Beyond metrizable hosts](preserved-codex/16411-scoped/BeyondMetrizableHostsExact.lean#L608) · [Internal topology and conditional host contrast](preserved-codex/16411-internal-topology/Corollary16411.lean) | The actual simultaneous central involution is unconditionally checked. The positive SIN conclusion still needs the §16.4.10 GCH metrizable SIN universal-host producer, and the relative-consistency statement needs its actual forcing transfer. [Verification](preserved-codex/16411-scoped/README.md) `IU16411.internal_topology` checks the Factors and Powers calculations; the host conclusion still requires actual GCH consistency, extension realization, internal metric inputs and central omission from §16.4.10. [Verification](preserved-codex/16411-internal-topology/receipts/named-kernel.log) |
| §16.4.12 | [Cohen spectra via ordinary subset names and representation](preserved-codex/16412-model-trace/src/SpectrumFromModel.lean#L50-L79) · [Conditional Cohen spectrum](preserved-codex/16412-scoped/src/CohenSpectrum16412.lean#L54) · [Exact internal spectrum in a supplied contrast extension](preserved-codex/16412-internal-spectrum/src/ExactSpectrum16412.lean) | The checked spectrum and attainment use a supplied exact `IU16410.CohenExtension` plus `Full E E.ground.K`, the representation of every external subset of the old K. Ordinary subset names are constructed in the supplied model; a checked diagonal obstruction shows why a countable-ground trace does not meet the remaining full-representation premise. [Verification](preserved-codex/16412-model-trace/README.md) `IU16410.Spectrum.printed_16412` proves both attained minima, prime restrictions and unrestricted hosts on the exact supplied `CohenExtension` and `Contrast`. It does not construct the §16.4.10 extension or discharge its GCH, realization, metric and central-omission inputs. [Verification](preserved-codex/16412-internal-spectrum/receipts/kernel.log) |
| §16.4.3 | [Fixed and moving outputs](preserved-codex/1643-scoped/src/FixedAndMovingOutputs.lean#L26) · [Decoder inside the same Hechler extension](preserved-codex/1643-internal-hechler/src/IU1643DPair.lean) | Checked ordinary decoder and rectangle minima, and concrete countermodels to both universal implications over infinite cardinals. The printed GCH and Hechler realization and formal syntactic nonprovability are not asserted. These components are used unchanged in the [whole displayed corollary](preserved-codex/1643/src/IU1643Result.lean#L60-L78). [Verification](preserved-codex/1643-scoped/README.md) The decoder, coordinate maps, boundedness and both list minima are interpreted in the original matched ground and Hechler extension. The independent extension-ZFC assertion and the stronger LMSW separation remain open; the existing numbered result is unchanged. [Verification](preserved-codex/1643-internal-hechler/receipts/checks.tsv) |
| §2.2.2 | [Internal support receiver](preserved-codex/222-internal-support/IU222Scope.lean); [Native internal fair-budget laws](preserved-codex/222-native-internal-law/src/IU222InternalLaw.lean) | For arbitrary internal membership models, `IU222FO.support_of_inputs` consumes explicit `FairFacts`, `FiniteSlices` and `CaptureFor` for the infinite case. The corresponding same-model law, slices and actual infinite capture are not constructed by this component. [Verification](preserved-codex/222-internal-support/reports/axioms.txt) [Native verification](preserved-codex/222-native-internal-law/README.md): actual full-product nonnullity, and under internal AD countable typical intersections and null unions. No completed law, sections, zero-one, finite slices, or capture. |
| §2.2.4 | [Internal matching and the standard-cut obstruction](preserved-codex/224-internal-family/Physical224.lean); [Same-carrier finite matching tests](preserved-codex/224-native-carrier-join/src/OrbitJoin224.lean#L37) | `finite_RK` checks finite-family matching and event transport under explicit same-model laws. `cut_join`, `cut_null` and `no_fair_read` check standard-coordinate interleaving and the fair-pushforward obstruction in externally countable models. Actual independent completed law, countably infinite extraction and §2.2.2 support remain. [Verification](preserved-codex/224-internal-family/README.md) The [new join](preserved-codex/224-native-carrier-join/README.md) verifies simultaneous finite tests and outer-ultrafilter transfer under supplied same-model rules, not the one-tape comparison, infinite capture, or the printed matching iff. |
| §3.2.3 | [Internal fiber sizes from actual canonization](preserved-codex/323-model-relative/src/IU323Exact.lean) | `IU323.fiber_sizes_3_2_3` proves both pullback and image fiber calculations given the actual `Canonized` input with arity `T → Nat`. It does not produce the shared §3.1.1/§3.2.1 canonical copy. [Verification](preserved-codex/323-model-relative/logs/final-audit.log) |
| §11.12.1 | [Ground quotients and measured-creature calculations](preserved-codex/11121-forcing-calculations/src/IU11121Ground.lean) | Ground quotient satisfaction, measured-creature cuts and weights, the Carlson filter and a conditional third-row simultaneous seed. Full CH iteration and regularity, GCH random/Carlson transfer and the §11.12.2 bridge are not claimed. [Verification](preserved-codex/11121-forcing-calculations/receipts/axioms.json) |
| §2.2.1 | [Fair and category finite heads in transitive membership models](preserved-codex/221-transitive/transitive/HeadInternalTransfer.lean) | Exact `InternalRHead.infinite_capture` and `ls_cor_rhead` on the supplied transitive model and internal AD, including both infinite capture modes. Actual arbitrary pure-membership-model internal finite packs and numbering remain. [Verification](preserved-codex/221-transitive/transitive/logs/V1audit.txt) |
| §8.9.2 | [Internal small-test category and finite banks](preserved-codex/892-internal-tests/delta/src/IU892DRegularity.lean) | Internal Baire and all-word capture from AD, coded finite prefixes and unary/pair bank work, and the diffuse measure reduction. The actual positive closed monochromatic measure-game piece, mixed law, and simultaneous lottery and budget remain. [Verification](preserved-codex/892-internal-tests/README.md) |
| §3.1.1 | [Internal marked selection and readout](preserved-codex/311-internal-conditional/src/IU311Readout.lean); [ordinary finite-symbol Borel lift](preserved-codex/311-native-finite-symbols/src/IU311FiniteSymbols.lean#L404-L423); [Exact marked-column enumeration](preserved-codex/311-native-finite-symbols/src/IU311MarkedBank.lean#L600); [Same-bank ordinary ordinal readout](preserved-codex/311-native-finite-symbols/src/IU311OrdinalReadout.lean#L245-L254); [One common omitted Cantor set](preserved-codex/311-native-finite-symbols/src/IU311Omit.lean#L227-L238); [Ordinary Borel flat-list input](preserved-codex/311-native-finite-symbols/src/IU311NativeList.lean#L242-L248) | The internal selection and projection still require same-copy marked category/KU, ordinal union and actual pool realization. The separate ordinary component supplies one padded all-arity finite-meet shape lift on an actual three-column bank; that component alone does not canonize list or ordinal answers. [Internal verification](preserved-codex/311-internal-conditional/receipts/check.log), [ordinary verification](preserved-codex/311-native-finite-symbols/README.md) The [marked component](preserved-codex/311-native-finite-symbols/MARKED-ENUMERATION.md) keeps the finite reservation and enumerates each scheduled occupied column exactly on the actual bank. The [ordered/readout chain](preserved-codex/311-native-finite-symbols/ORDERED-AND-ORDINAL-ADDENDA.md) fixes all countably many countably ranged readable tests by actual finite-meet shape on one Borel-liftable copy, not arbitrary list answers or an internal AD theorem. The [ordinary Borel first-paragraph construction](preserved-codex/311-native-finite-symbols/ORDINARY-CANTOR-OMISSION.md) puts shape readout and all stated countable Borel list omissions on one copy, with no least-support or free-block claim. The [flat-list adapter input](preserved-codex/311-native-finite-symbols/BOREL-LIST-INPUT.md) supplies exact ordinary Borel validity, enumeration and part-permutation invariance, but no nominal §2.1.1 capture or least support. |
| §4.10.1 | [Internal cardinal-threshold receiver](preserved-codex/4101-internal-thresholds/src/IU4101Result.lean) | The exact conditional receiver preserves the original model and countable ordinal. It requires actual raw address-tree interval geometry and attainment, as well as the same-model common-kernel, generic selector/range recoding and relative L[p] inputs. [Verification](preserved-codex/4101-internal-thresholds/checks/summary.log) |
| §4.10.2 | [Internal class readers and quotient descent](preserved-codex/4102-native-descent/src/IU4102CommonDescent.lean#L61-L125); [Height-one and successor values](preserved-codex/4102-native-descent/RANK-VALUE-ADDENDA.md); [Internal limit values and prefix readout](preserved-codex/4102-native-descent/LIMIT-AND-PREFIX-ADDENDA.md); [Conditional sharp bounds receiver](preserved-codex/4102-native-descent/src/IU4102Bounds.lean#L63-L68); [Addressed rows, paths and functional recursion](preserved-codex/4102-native-descent/ADDRESS-AND-RECURSION.md); [Internal tower existence](preserved-codex/4102-native-descent/src/IU4102TowerExists.lean#L84-L87) | Constructs the entire internal canonical class-map family and pulls every kernel intersection back along one quotient injection. Requires actual prefix geometry, an addressed presentation, a Borel common canonizer and legal kernel data. [Verification](preserved-codex/4102-native-descent/README.md) The two value presentations operate over supplied towers and identify the appropriate rows with attainable literal roster ranges; no higher addressed geometry or AD canonizer is added. Actual rank-reader and limit-value graphs and a conditional all-cuts prefix presentation are checked; the addressed evaluator and identification, interval attainment and internal AD canonizer remain. The [bounds package](preserved-codex/4102-native-descent/CONDITIONAL-BOUNDS.md) proves the actual minimum and lower, upper, and sharp-iff conclusions from given real `Presentation`, `PrefixGeometry`, `Attained` and `Simultaneous`. The checked address readers and unbounded first-order recursion still consume actual internal node banks and total steps; they do not supply the global presentation or AD canonization. The [new tower](preserved-codex/4102-native-descent/TOWER-EXISTENCE.md) is produced from the original ladder without assuming a tower; no addressed geometry, attainment or AD canonization is added. |
| §6.1.1 | [Internal simultaneous well-orders from an ordinal decoder](preserved-codex/611-native-ordinal-order/src/IU611NativeOrdinalBind.lean#L49-L65) | Derives the original same-model simultaneous well-order assignment from a supplied functional first-order ordinal decoder with pointwise coverage; the AD+ production of that decoder and the full sharp bound are not claimed. [Verification](preserved-codex/611-native-ordinal-order/README.md) |
| §3.2.2 | [Portable fifteen-rule receivers](preserved-codex/322-portable-receivers/IU322Portable.lean) | The exact finite rule family, uniqueness and distinct realization on the supplied copy plus the internal tagging, counts and admissible-map receivers are checked. Actual mixed ordinal copy, ordinary unary free block and the corresponding internal producers remain. [Verification](preserved-codex/322-portable-receivers/receipts/verification.log) |
| §8.11.4 | [Ordinary Borel equivalence of Yu's three principles](preserved-codex/8114-ordinary-yu/src/IUYuBorelEquivalence.lean) | The Borel determinacy, relative-randomness and uniform-basis formulations are equivalent in the checked classical formalization. The independent ZF+DC-only interpretation is not asserted. [Verification](preserved-codex/8114-ordinary-yu/evidence/strict-and-kernel.txt) |
| §17.1.2 | [Represented graph adapter on both matched products](preserved-codex/1712-relative-adapter/src/IU1712Products.lean) | Both original Boolean products are preserved and the represented graph and family predicates, valency maps and roster comparison are checked under exact ground-code conditions. The compatible internal scale/name-family closure and ordinary extension existence remain open. [Verification](preserved-codex/1712-relative-adapter/receipt/status.json) |
| §6.2.1 | [Five verified internal AD⁺ implications](preserved-codex/621-internal-implications/src/Binding621.lean); [Literal selector and shared product transport](preserved-codex/621-native-products/src/IU621NativeSharedProducts.lean#L54-L69) | The actual arbitrary-model `qsum_verified` gives five arrows on the printed carriers. The full conclusion needs the same-model HCForward of §6.1.1; (2)→(3), and the separate remaining well-order/bad-row obligations are not claimed. [Verification](preserved-codex/621-internal-implications/new-names.tsv) The [new verified transport](preserved-codex/621-native-products/README.md) consumes same-model simultaneous well-orders and the three pointwise product witnesses; it does not supply them. |
| §6.4.1 | [Internal arity and conditional X₁/X₃ receivers](preserved-codex/641-internal-arity/src/IU641Residual.lean) | Internal codings, splitting/local interval arguments, retained-center diagonal and exact conditional X₁/X₃ proofs. LiftSource, SingleSource, SquareSource, BatchSource and FixedJ remain open. [Verification](preserved-codex/641-internal-arity/receipts/imported-kernel.txt) |
| §13.B.4 | [Internal indiscernible tests and collapse](preserved-codex/13b4-internal-indiscernibles/src/IUActualIndiscernibleInternalTests.lean) | Actual membership-formula satisfaction, term quotients, bounded names and collapse inside the specified Vκ model. Genuine C07 observations, level graph and order, intrinsic syntax and transfer to internal L[x] remain. [Verification](preserved-codex/13b4-internal-indiscernibles/receipts/05-internal/checks.log) |
