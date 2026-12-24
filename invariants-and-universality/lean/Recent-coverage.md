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
| 16.4.6 | [BinaryHostOmissionExact](verified/followup/BinaryHostOmissionExact.lean) |
| 16.4.7 | [OmittedGroupSimultaneousExact](verified/followup/OmittedGroupSimultaneousExact.lean) |
| 16.4.8 | [OmittedGroupPoolExact](verified/followup/OmittedGroupPoolExact.lean) · [OmittedGroupSimultaneousExact](verified/followup/OmittedGroupSimultaneousExact.lean) |
| 16.4.9 | [OmittedMetrizableGroupsExact](verified/followup/OmittedMetrizableGroupsExact.lean) |
| 17.6.5 | [HolyQuestionFourOneExact](verified/followup/HolyQuestionFourOneExact.lean) |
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

