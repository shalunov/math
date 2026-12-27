import GroundValues16412

/-! Audits the ten new production modules and reports the exact import graph. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option format.width 160

#check IU16410.TraceRealization.condition_of_generic
#check IU16410.CohenRealization.concrete_extension_realization
#check IU16410.Spectrum.uniform_16412
#check IU16410.Spectrum.concrete_16412
#check IU16410.Spectrum.from_GCH
#print IU16410.Spectrum.Computation
#print IU16410.Spectrum.SpectrumMap
#print IU16410.Spectrum.TwoValues
#print IU16410.Spectrum.Agrees
#print IU16410.Spectrum.ExactSpectrum
#print IU16410.Spectrum.ExactAt
#print IU16410.Spectrum.Minimum
#print IU16410.Spectrum.Covers
#print IU16410.Spectrum.literalGuests
#print IU16410.Spectrum.NamedObstruction
#print IU16410.ContinuumOmission
#print IU16410.DiscreteOmission

#print axioms IU16410.Spectrum.NameSection
#print axioms IU16410.Spectrum.NameSection.injective
#print axioms IU16410.Spectrum.NameSection.family
#print axioms IU16410.Spectrum.ordinary_section
#print axioms IU16410.Spectrum.comparison
#print axioms IU16410.Spectrum.append_group
#print axioms IU16410.Spectrum.omegaTwo_infinite
#print axioms IU16410.Spectrum.split_size
#print axioms IU16410.Spectrum.witness_at_threshold
#print axioms IU16410.Spectrum.discrete_of_spectrum
#print axioms IU16410.Spectrum.spectrum_iff_discrete
#print axioms IU16410.Spectrum.spectrum_iff_corollary
#print axioms IU16410.Spectrum.Subtest
#print axioms IU16410.Spectrum.subgroup_test
#print axioms IU16410.Spectrum.PowerTest
#print axioms IU16410.Spectrum.power_test
#print axioms IU16410.Spectrum.FinTest
#print axioms IU16410.Spectrum.GuestTest
#print axioms IU16410.Spectrum.dGuestTest
#print axioms IU16410.Spectrum.mode
#print axioms IU16410.Spectrum.guest_test
#print axioms IU16410.Spectrum.EmbedTest
#print axioms IU16410.Spectrum.embed_test
#print axioms IU16410.Spectrum.IntoCode
#print axioms IU16410.Spectrum.into_code
#print axioms IU16410.Spectrum.CoverTest
#print axioms IU16410.Spectrum.dEmbedTest
#print axioms IU16410.Spectrum.dIntoCode
#print axioms IU16410.Spectrum.dCoverTest
#print axioms IU16410.Spectrum.Achievable
#print axioms IU16410.Spectrum.achievable
#print axioms IU16410.Spectrum.LeastTest
#print axioms IU16410.Spectrum.dLeastTest
#print axioms IU16410.Spectrum.least_test
#print axioms IU16410.Spectrum.minimum_exists
#print axioms IU16410.Spectrum.large_list
#print axioms IU16410.Spectrum.minimum_all
#print axioms IU16410.Spectrum.Eligible
#print axioms IU16410.Spectrum.prime_nat
#print axioms IU16410.Spectrum.prime_ne_zero
#print axioms IU16410.Spectrum.mode_zero
#print axioms IU16410.Spectrum.mode_prime
#print axioms IU16410.Spectrum.Eligible.nat
#print axioms IU16410.Spectrum.SpectrumDomain
#print axioms IU16410.Spectrum.domain_exists
#print axioms IU16410.Spectrum.SpectrumMap
#print axioms IU16410.Spectrum.spectrum_map
#print axioms IU16410.Spectrum.AllValues
#print axioms IU16410.Spectrum.SpectrumMap.values
#print axioms IU16410.Spectrum.SpectrumMap.small
#print axioms IU16410.Spectrum.ground_product
#print axioms IU16410.Spectrum.NamedSubset
#print axioms IU16410.Spectrum.name_subset
#print axioms IU16410.Spectrum.NamedSchedule
#print axioms IU16410.Spectrum.name_schedule
#print axioms IU16410.Spectrum.LargeNames
#print axioms IU16410.Spectrum.PrimeThreshold
#print axioms IU16410.Spectrum.threshold_iff
#print axioms IU16410.Spectrum.NamedObstruction
#print axioms IU16410.Spectrum.obstruction_of_cover
#print axioms IU16410.Spectrum.failure_iff
#print axioms IU16410.Spectrum.onFilter
#print axioms IU16410.Spectrum.filter_iff
#print axioms IU16410.Spectrum.LargeValues
#print axioms IU16410.Spectrum.values_iff_spectrum
#print axioms IU16410.Spectrum.Computation
#print axioms IU16410.Spectrum.compute
#print axioms IU16410.Spectrum.concrete_16412
#print axioms IU16410.Spectrum.from_GCH
#print axioms IU16410.Spectrum.TwoValues
#print axioms IU16410.Spectrum.two_values
#print axioms IU16410.Spectrum.lift_two_values
#print axioms IU16410.Spectrum.TwoValues.read
#print axioms IU16410.Spectrum.Agrees
#print axioms IU16410.Spectrum.agrees_iff
#print axioms IU16410.Spectrum.uniform_16412

run_cmd do
  let header := (← Lean.getEnv).header
  let fresh := #[`UniformNames16412, `ExactThreshold16412, `GuestFormula16412, `CoverFormula16412, `LeastCardinal16412, `SpectrumMap16412, `SpectrumName16412, `ThresholdGraph16412, `ConcreteSpectrum16412, `GroundValues16412]
  let stock := #[`CohenModel, `CohenGeneric, `InternalGroups, `InternalTopology, `InternalMetric, `InternalCardinals, `InternalOmission, `FixedCardinalConsistency, `Separation16410, `Selection16410, `Comparison16410, `CohenEvaluation16410, `InternalMaps16410, `OmegaCard16410, `InternalSize16410, `Iteration16410, `OmegaPair16410, `ContinuumSize16410, `OrdinalFacts16410, `Cofinalities16410, `InternalOrder16410, `RankBound16410, `SquareOrder16410, `Square16410, `WeightSize16410, `UnionBound16410, `GroundPower16410, `CountableFamilies16410, `CohenConditions16410, `CohenPoset16410, `CohenRoster16410, `FiniteConditions16410, `CohenSlice16410, `CohenCCC16410, `AntichainChoice16410, `NiceNames16410, `CohenConstructor16410, `AlephUnique16410, `CohenParameters16410, `GraphNames16410, `GroundCover16410, `CardinalPreservation16410, `OldOrdinals16410, `CofinalityTransfer16410, `Preservation16410, `FixedCardinal, `ActualSecondSignedDTwo, `IU1637Cohen, `CohenNames, `TraceRealization, `OrdinaryNames, `TraceClosureProof, `ModelSeparation, `GroundClosure, `CheckRelation, `GenericComparison, `ValuationTransport, `CheckTruth, `OrdinaryFromModel, `InternalNames16412, `RowDiagonal16412, `GroupTables16412, `PowerGroup16412, `ProductCoordinates16412, `EnlargeGuest16412, `InternalList16412, `InternalMinimum16412, `InternalRecursion16412, `BoundedHull16412, `SubgroupHull16412, `InternalPerm16412, `FreeActions16412, `RegularCopies16412, `AlignActions16412, `ExtendAction16412, `ActionTypes16412, `ClosedActions16412, `CopyActions16412, `ActionGraphs16412, `UnionActions16412, `ActionSteps16412, `ActionChain16412, `SmallSpectrum16412, `DerivedProfile16412, `ExactSpectrum16412, `InternalCentralPool16410, `SINNeighborhood16410, `InternalCentralKill16410, `InternalBinaryRows16410, `InternalRankedSquare16410, `InternalMissingColors16410, `InternalOmittedGraph16410, `IU11121Language, `IU11121ModelTests, `IU11121Rows, `IU11121Hull, `IU11121HullSets, `IU11121Generic, `IU11121Countable, `IU11121Names, `IU11121Meeting, `IU11121Truth, `CohenQuotientTruth16410, `GroundCheckNames16410, `GroundCheckConstruction16410, `GroundCheckCoherence16410, `GroundTransitiveCover16410, `CohenGroundCCC16410, `CohenBinaryCertificates16410, `CohenNameMatching16410, `CohenQuotientExtensional16410, `IU11121Syntax, `CohenQuotientUnion16410, `CohenForcingDefinable16410, `CohenQuotientSeparation16410, `CohenOrdinaryFilterTruth16410, `CohenGenericObject16410, `CohenValChart16410, `CohenLiteralVal16410, `CohenQuotientPowerSet16410, `IU11121Sequence, `IU11121Boolean, `IU11121Bits, `IU11121Union, `CohenQuotientCarrier16410, `CohenQuotientFoundation16410, `GroundRankStages16410, `CohenQuotientReplacement16410, `CohenChoiceFragment16410, `CohenSubordinalCollapse16410, `CohenQuotientChoice16410, `CohenQuotientInfinity16410, `CohenQuotientZFConstants16410, `CohenCCCFibres16410, `CohenWeakOrdinals16410, `CohenConcreteCardinals16410, `CohenConcreteExtension16410, `SkolemSyntax16410, `SkolemHull16410, `SkolemTransfer16410]
  for n in fresh ++ stock do
    unless header.moduleNames.contains n do throwError "not reached {n}"
  for n in header.moduleNames, md in header.moduleData do
    IO.println ("REACH " ++ toString n ++ "\t" ++ String.intercalate "," (md.imports.toList.map fun i => toString i.module))
    if fresh.contains n then
      for d in md.constants do
        if d.isPartial || d.isUnsafe then throwError "non-total {d.name}"
        if let .axiomInfo _ := d then throwError "new axiom {d.name}"
        let used ← Lean.collectAxioms d.name
        for a in used do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unapproved axiom {a} from {d.name}"
        IO.println ("AX " ++ toString n ++ "\t" ++ toString d.name ++ "\t" ++ String.intercalate "," (used.toList.map toString))
    if fresh.contains n || stock.contains n then
      for d in md.constants do
        let edges := d.getUsedConstantsAsSet.toList.map toString
        IO.println ("USES " ++ toString n ++ "\t" ++ toString d.name ++ "\t" ++ String.intercalate "," edges)
