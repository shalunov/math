import IU222CommonDistance

open Lean IU16410 IU823FO IU821FO IU221FO IU222FO IU222FO.Decode IU223FO.Slice
open IU222FO.Dyadic
universe u
set_option autoImplicit false

#check (@IU222FO.Decode.posterior_energy :
  ∀ {M : Model.{u}} {P : Real M → Prop} {X Y Z : Real M → Real M},
    AD M → ChangeData P X Y Z → AE M (PosteriorEnergy P X Y Z))
#check (@IU222FO.Decode.conditional_variation_tail :
  ∀ {M : Model.{u}} {P : Real M → Prop} {X Y : Real M → Real M}
    {T : N M → Real M → Prop}, AD M → Region M P → SignalD M X → SignalD M Y →
    ChoiceDef M T → ∀ i o d b a n c,
    MassLE (fun r => P r ∧ c ≤ conditionalVariation P X Y T i o d b a n r)
      P c (weighted a (plus (square b) (weighted n (plus b b)))))
#check (@IU222FO.Decode.eventual_of_late :
  ∀ {M : Model.{u}} {G : M.obj} {T : N M → Real M → N M} {E : Real M}
    {k n b d : N M} {f : Fn M}, AD M → Chart k f → n ≤ pow k → Indices M T →
    0 < d → StrongReads k f G E n T b d → Eventual G n)
#check IU222FO.Decode.obstruction_posterior
#check IU222FO.Decode.transported_reading
#check IU222FO.Decode.updates_slot
#check IU222FO.Decode.common_distance_event
#check IU222FO.Decode.through_common
#check IU222FO.Decode.CommonDistance
#check IU222FO.Decode.Eventual
#check IU222FO.FiniteSlices
#check IU222FO.Unordered
#check IU222FO.Singleton

#print axioms IU222FO.Decode.shear_degree
#print axioms IU222FO.Decode.shear_agree
#print axioms IU222FO.Decode.cofinal_pull
#print axioms IU222FO.Decode.safe_code
#print axioms IU222FO.Decode.affine_pair
#print axioms IU222FO.Decode.label_bijection
#print axioms IU222FO.Decode.recoders
#print axioms IU222FO.Decode.accepted_size
#print axioms IU222FO.Decode.uniform_iff
#print axioms IU222FO.Decode.tagged_change
#print axioms IU222FO.Decode.comparison_borel
#print axioms IU222FO.Decode.ChangeData.code
#print axioms IU222FO.Decode.index_approx
#print axioms IU222FO.Decode.units_add
#print axioms IU222FO.Decode.lifted_law
#print axioms IU222FO.Decode.digit_bayes
#print axioms IU222FO.Decode.digit_index_banks
#print axioms IU222FO.Decode.best_predictor
#print axioms IU222FO.Decode.returns_weigh
#print axioms IU222FO.Decode.settles_ae
#print axioms IU222FO.Decode.limit_readout
#print axioms IU222FO.Decode.posterior_lower
#print axioms IU222FO.Decode.posterior_upper
#print axioms IU222FO.Decode.learns_ae
#print axioms IU222FO.Decode.conditional_bayes
#print axioms IU222FO.Decode.every_child
#print axioms IU222FO.Decode.updates_ae
#print axioms IU222FO.Decode.paired_law
#print axioms IU222FO.Decode.digit_energy_tail
#print axioms IU222FO.Decode.conditional_variation_tail
#print axioms IU222FO.Decode.finite_variation
#print axioms IU222FO.Decode.simultaneous_variation
#print axioms IU222FO.Decode.posterior_energy
#print axioms IU222FO.Decode.domain_normalizer
#print axioms IU222FO.Decode.domain_cylinder
#print axioms IU222FO.Decode.eventual_of_late
#print axioms IU222FO.Decode.missed_positive
#print axioms IU222FO.Decode.obstruction_posterior
#print axioms IU222FO.Decode.transported_reading
#print axioms IU222FO.Decode.updates_slot
#print axioms IU222FO.Decode.distance_triangle
#print axioms IU222FO.Decode.common_distance_event

run_cmd do
  let env ← getEnv
  for (n,m) in #[ (`IU222FO.Decode.Eventual,`IU222SignedReadout),
      (`IU222FO.Decode.support_or_residue,`IU222ObstructionCore),
      (`IU222FO.Decode.matching,`IU222MatchedCodes),
      (`IU222FO.Decode.inverse_match,`IU222MatchedCodes),
      (`IU222FO.CertifiedRecoding.tLe_iff_certificates,`IU222CertifiedRecognition),
      (`IU222FO.CertifiedRecoding.borel_recode_and_recover,`IU222CertifiedBorelIndex),
      (`IU222FO.FiniteSlices,`IU222Conditional),
      (`IU222FO.Decode.conditional_variation_tail,`IU222ConditionalVariation),
      (`IU222FO.Decode.posterior_energy,`IU222PosteriorEnergy),
      (`IU222FO.Decode.eventual_of_late,`IU222LateLabels),
      (`IU222FO.Decode.obstruction_posterior,`IU222ObstructionPosterior),
      (`IU222FO.Decode.transported_reading,`IU222CarryReadings),
      (`IU222FO.Decode.CommonDistance,`IU222CommonDistance) ] do
    let some i := env.getModuleIdxFor? n | throwError "missing {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "wrong origin for {n}"
    IO.println s!"ORIGIN {n} {m}"
  let mut count := 0
  for m in #[`IU222DigitGrid,
      `IU222CarryBits,
      `IU222CarryInverse,
      `IU222GridHaar,
      `IU222OrbitWords,
      `IU222CarryCore,
      `IU222AffineActions,
      `IU222DigitDifference,
      `IU222LiftedRecords,
      `IU222LabelChart,
      `IU222UniformTag,
      `IU222TagBudgets,
      `IU222ObservationLaw,
      `IU222JointCells,
      `IU222EventUnits,
      `IU222UnitBounds,
      `IU222UnitAdd,
      `IU222MassTransport,
      `IU222LiftedLaw,
      `IU222Products,
      `IU222RatioCuts,
      `IU222TestedBayes,
      `IU222NestedForecast,
      `IU222LeastForecast,
      `IU222MajorityCut,
      `IU222PredictorBit,
      `IU222MassOrder,
      `IU222CountableTests,
      `IU222StoppingCells,
      `IU222ReturningTests,
      `IU222PosteriorCrossing,
      `IU222PosteriorLimit,
      `IU222Calibration,
      `IU222HistoryStops,
      `IU222RepeatedHistory,
      `IU222HistoryLimit,
      `IU222PosteriorTruth,
      `IU222PosteriorLearns,
      `IU222Refinement,
      `IU222BayesTests,
      `IU222BayesCode,
      `IU222ConditionalBayes,
      `IU222FibreWitness,
      `IU222BranchReadings,
      `IU222UpdateLaw,
      `IU222PairedPosterior,
      `IU222BoundedRounding,
      `IU222InternalCharge,
      `IU222ChargePartition,
      `IU222LayerCost,
      `IU222LayerAddition,
      `IU222DepthTests,
      `IU222PosteriorRanks,
      `IU222RankCross,
      `IU222SquareCharge,
      `IU222EnergyStep,
      `IU222SquarePath,
      `IU222EnergyBound,
      `IU222SquareTail,
      `IU222ConditionalCharge,
      `IU222TallyBound,
      `IU222ConditionalSums,
      `IU222ConditionalVariation,
      `IU222VariationBank,
      `IU222VariationTails,
      `IU222FiniteVariation,
      `IU222SimultaneousEnergy,
      `IU222PosteriorEnergy,
      `IU222LateLabels,
      `IU222AcceptedLaw,
      `IU222ObstructionPosterior,
      `IU222CellTransport,
      `IU222CarryReadings,
      `IU222DigitCandidates,
      `IU222SquareChange,
      `IU222SumTriangle,
      `IU222CommonDistance] do
    let some i := env.header.moduleNames.findIdx? (· == m) | throwError "module missing {m}"
    let cs := env.header.moduleData[i]!.constants
    for c in cs do
      let axs ← collectAxioms c.name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected dependency {ax} in {c.name}"
      IO.println s!"AXIOMS {c.name} {axs}"
    count := count + cs.size
    IO.println s!"MODULE {m} {cs.size} declarations standard only"
  IO.println s!"TOTAL {count} declarations standard only"
