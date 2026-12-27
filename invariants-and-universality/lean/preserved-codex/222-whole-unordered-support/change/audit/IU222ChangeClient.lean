import IU222SupportCut

open Lean IU16410 IU823FO IU821FO IU221FO IU222FO IU222FO.Decode IU223FO.Slice
open IU222FO.Dyadic
universe u
set_option autoImplicit false

#check (@IU222FO.Decode.common_distance :
  ∀ {M : Model.{u}} {P : Real M → Prop} {X Y Z : Real M → Real M}
    {d : N M} {f : Fn M}, AD M → ChangeData P X Y Z → ∀ o, 0 < d → Chart d f →
    CommonDistance P X Y Z o d f)
#check (@IU222FO.Decode.all_depth_read :
  ∀ {M : Model.{u}} {G : M.obj} {x C E : Real M} {T : N M → Real M → N M}
    {D₀ : N M → N M → Real M → N M → N M} {n : N M},
    AD M → Obstruction x n G C E → Indices M T → PredictorD M D₀ →
    AE M (Revealed G n T D₀) → ∀ m k,
      ∃ B W, Bound W (S k) ∧ ChoiceDef M (Avoid x W k) ∧
        (∀ h, Thin (Avoid x W k h) k) ∧ AE M (PathRead x E G n m (ticket G T D₀) B W k))
#check (@IU222FO.Decode.Expansion.no_revelation :
  ∀ {M : Model.{u}} {G : M.obj} {x C E : Real M} {n : N M},
    AD M → Obstruction x n G C E → ¬ Eventual G n)
#check (IU222FO.Decode.support_or_persistent :
  ∀ M : Model.{u}, AD M →
    (FiniteSlices M ∧ Unordered M ∧ Singleton M) ∨ ∃ x n G C E k f, Remaining (M:=M) x n G C E k f)
#check IU222FO.FiniteSlices
#check IU222FO.Unordered
#check IU222FO.Singleton
#check IU222FO.Decode.Directions.Separated
#check IU222FO.Decode.Directions.Straight
#check IU222FO.Decode.Remaining
#check IU222FO.Decode.Compared
#check IU222FO.Decode.ProfileResidue
#check IU222FO.Decode.all_scales
#check IU222FO.Decode.squared_posterior
#check IU222FO.Decode.common_distance
#check IU222FO.Decode.square_change
#check IU222FO.Decode.rank_transport
#check IU222FO.Decode.move_inverse
#check IU222FO.Decode.move_difference
#check IU222FO.Decode.tagged_all
#check IU222FO.Decode.actual_labels
#check IU222FO.Decode.masked_trace
#check IU222FO.Decode.shift_family
#check IU222FO.Decode.shift_rises
#check IU222FO.Decode.path_mask
#check IU222FO.Decode.fixed_table
#check IU222FO.Decode.all_depth_read
#check IU222FO.Decode.three_systems
#check IU222FO.Decode.uniform_bound
#check IU222FO.Decode.durable_positive
#check IU222FO.Decode.vote_supply
#check IU222FO.Decode.durable_vote
#check IU222FO.Decode.search_votes
#check IU222FO.Decode.eventual_pressure
#check IU222FO.Decode.vote_evidence_test
#check IU222FO.Decode.Expansion.contraction
#check IU222FO.Decode.Expansion.no_revelation
#check IU222FO.Decode.Expansion.no_pressure
#check IU222FO.Decode.Directions.direction_free
#check IU222FO.Decode.Directions.labeling
#check IU222FO.Decode.Directions.joint_expense
#check IU222FO.Decode.Directions.triple_labels
#check IU222FO.Decode.Directions.Triple.misses
#check IU222FO.Decode.Likelihood.growth
#check IU222FO.Decode.Likelihood.parts_chain
#check IU222FO.Decode.Likelihood.paths
#check IU222FO.Decode.Likelihood.overshoot
#check IU222FO.Decode.Likelihood.recurrent_advantage
#check IU222FO.Decode.Likelihood.neighbors
#check IU222FO.Decode.Directions.classify_ball
#check IU222FO.Decode.Directions.straighten_from_anchor
#check IU222FO.Decode.Directions.straighten
#check IU222FO.Decode.Directions.close_cofinal
#check IU222FO.Decode.Directions.escape_all
#check IU222FO.Decode.Directions.wide
#check IU222FO.Decode.Directions.alternative
#check IU222FO.Decode.Directions.Triple.outcome
#check IU222FO.Decode.Likelihood.low_of_misses
#check IU222FO.Decode.Likelihood.residual_path
#check IU222FO.Decode.profile_residue
#check IU222FO.Decode.support_or_persistent
#check IU222FO.Decode.Remaining.instance_exists

#print axioms IU222FO.Decode.all_scales
#print axioms IU222FO.Decode.squared_posterior
#print axioms IU222FO.Decode.common_distance
#print axioms IU222FO.Decode.square_change
#print axioms IU222FO.Decode.rank_transport
#print axioms IU222FO.Decode.move_inverse
#print axioms IU222FO.Decode.move_difference
#print axioms IU222FO.Decode.tagged_all
#print axioms IU222FO.Decode.actual_labels
#print axioms IU222FO.Decode.masked_trace
#print axioms IU222FO.Decode.shift_family
#print axioms IU222FO.Decode.shift_rises
#print axioms IU222FO.Decode.path_mask
#print axioms IU222FO.Decode.fixed_table
#print axioms IU222FO.Decode.all_depth_read
#print axioms IU222FO.Decode.three_systems
#print axioms IU222FO.Decode.uniform_bound
#print axioms IU222FO.Decode.durable_positive
#print axioms IU222FO.Decode.vote_supply
#print axioms IU222FO.Decode.durable_vote
#print axioms IU222FO.Decode.search_votes
#print axioms IU222FO.Decode.eventual_pressure
#print axioms IU222FO.Decode.vote_evidence_test
#print axioms IU222FO.Decode.Expansion.contraction
#print axioms IU222FO.Decode.Expansion.no_revelation
#print axioms IU222FO.Decode.Expansion.no_pressure
#print axioms IU222FO.Decode.Directions.direction_free
#print axioms IU222FO.Decode.Directions.labeling
#print axioms IU222FO.Decode.Directions.joint_expense
#print axioms IU222FO.Decode.Directions.triple_labels
#print axioms IU222FO.Decode.Directions.Triple.misses
#print axioms IU222FO.Decode.Likelihood.growth
#print axioms IU222FO.Decode.Likelihood.parts_chain
#print axioms IU222FO.Decode.Likelihood.paths
#print axioms IU222FO.Decode.Likelihood.overshoot
#print axioms IU222FO.Decode.Likelihood.recurrent_advantage
#print axioms IU222FO.Decode.Likelihood.neighbors
#print axioms IU222FO.Decode.Directions.classify_ball
#print axioms IU222FO.Decode.Directions.straighten_from_anchor
#print axioms IU222FO.Decode.Directions.straighten
#print axioms IU222FO.Decode.Directions.close_cofinal
#print axioms IU222FO.Decode.Directions.escape_all
#print axioms IU222FO.Decode.Directions.wide
#print axioms IU222FO.Decode.Directions.alternative
#print axioms IU222FO.Decode.Directions.Triple.outcome
#print axioms IU222FO.Decode.Likelihood.low_of_misses
#print axioms IU222FO.Decode.Likelihood.residual_path
#print axioms IU222FO.Decode.profile_residue
#print axioms IU222FO.Decode.support_or_persistent
#print axioms IU222FO.Decode.Remaining.instance_exists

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
      (`IU222FO.Decode.CommonDistance,`IU222CommonDistance),
      (`IU222FO.Decode.all_scales,`IU222AllScales),
      (`IU222FO.Decode.squared_posterior,`IU222ProductCharge),
      (`IU222FO.Decode.common_distance,`IU222CommonBound),
      (`IU222FO.Decode.square_change,`IU222CommonBound),
      (`IU222FO.Decode.rank_transport,`IU222DigitMotion),
      (`IU222FO.Decode.move_inverse,`IU222DigitMotion),
      (`IU222FO.Decode.move_difference,`IU222DigitMotion),
      (`IU222FO.Decode.tagged_all,`IU222TaggedBound),
      (`IU222FO.Decode.actual_labels,`IU222MaskedCocycle),
      (`IU222FO.Decode.masked_trace,`IU222MaskedCocycle),
      (`IU222FO.Decode.shift_family,`IU222FreeShifts),
      (`IU222FO.Decode.shift_rises,`IU222FreeShifts),
      (`IU222FO.Decode.path_mask,`IU222MovingMask),
      (`IU222FO.Decode.fixed_table,`IU222TicketSquare),
      (`IU222FO.Decode.all_depth_read,`IU222AllDepthRead),
      (`IU222FO.Decode.three_systems,`IU222ThreeSystems),
      (`IU222FO.Decode.uniform_bound,`IU222ThreeSystems),
      (`IU222FO.Decode.durable_positive,`IU222PressureCut),
      (`IU222FO.Decode.vote_supply,`IU222VoteSupply),
      (`IU222FO.Decode.durable_vote,`IU222DurableVote),
      (`IU222FO.Decode.search_votes,`IU222SearchVotes),
      (`IU222FO.Decode.eventual_pressure,`IU222SearchVotes),
      (`IU222FO.Decode.vote_evidence_test,`IU222SearchVotes),
      (`IU222FO.Decode.Expansion.contraction,`IU222Expansion),
      (`IU222FO.Decode.Expansion.no_revelation,`IU222Expansion),
      (`IU222FO.Decode.Expansion.no_pressure,`IU222Expansion),
      (`IU222FO.Decode.Directions.direction_free,`IU222DirectionFree),
      (`IU222FO.Decode.Directions.labeling,`IU222ComponentSlots),
      (`IU222FO.Decode.Directions.joint_expense,`IU222SystemPrices),
      (`IU222FO.Decode.Directions.triple_labels,`IU222ThreeLabels),
      (`IU222FO.Decode.Directions.Triple.misses,`IU222ThreeLabels),
      (`IU222FO.Decode.Likelihood.growth,`IU222LikelihoodGrowth),
      (`IU222FO.Decode.Likelihood.parts_chain,`IU222ConsecutiveDigits),
      (`IU222FO.Decode.Likelihood.paths,`IU222LikelihoodPaths),
      (`IU222FO.Decode.Likelihood.overshoot,`IU222Overshoot),
      (`IU222FO.Decode.Likelihood.recurrent_advantage,`IU222Overshoot),
      (`IU222FO.Decode.Likelihood.neighbors,`IU222BandTail),
      (`IU222FO.Decode.Directions.classify_ball,`IU222InvariantDistance),
      (`IU222FO.Decode.Directions.straighten_from_anchor,`IU222InvariantDistance),
      (`IU222FO.Decode.Directions.straighten,`IU222StraightProfiles),
      (`IU222FO.Decode.Directions.close_cofinal,`IU222StableGrids),
      (`IU222FO.Decode.Directions.escape_all,`IU222DiffuseComponent),
      (`IU222FO.Decode.Directions.wide,`IU222UniformSeparation),
      (`IU222FO.Decode.Directions.alternative,`IU222ComponentAlternative),
      (`IU222FO.Decode.Directions.Triple.outcome,`IU222ComponentAlternative),
      (`IU222FO.Decode.Likelihood.low_of_misses,`IU222FreeResidual),
      (`IU222FO.Decode.Likelihood.residual_path,`IU222FreeResidual),
      (`IU222FO.Decode.profile_residue,`IU222TaggedResidue),
      (`IU222FO.Decode.support_or_persistent,`IU222SupportCut),
      (`IU222FO.Decode.Remaining.instance_exists,`IU222SupportCut) ] do
    let some i := env.getModuleIdxFor? n | throwError "missing {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "wrong origin for {n}"
    IO.println s!"ORIGIN {n} {m}"
  let mut count := 0
  for m in #[`IU222ScaleBound,
      `IU222ScaleCompare,
      `IU222AllScales,
      `IU222FibreOrder,
      `IU222BranchRank,
      `IU222ProductGrid,
      `IU222ProductCharge,
      `IU222LayerCore,
      `IU222RowCharge,
      `IU222TailCharge,
      `IU222CommonBound,
      `IU222DigitMotion,
      `IU222MovingCosts,
      `IU222TaggedBound,
      `IU222OrbitTraces,
      `IU222PayloadTrace,
      `IU222SignedRows,
      `IU222MaskedCocycle,
      `IU222ColumnPorts,
      `IU222FreeShifts,
      `IU222MovingMask,
      `IU222TicketSquare,
      `IU222AllDepthRead,
      `IU222CommonBudget,
      `IU222ThreeSystems,
      `IU222MajorityLayer,
      `IU222ErrorTree,
      `IU222DepthBudget,
      `IU222DurableRoots,
      `IU222ScreenCut,
      `IU222PressureCut,
      `IU222PrefixVerifier,
      `IU222PacketHop,
      `IU222PacketSupply,
      `IU222MajorityLists,
      `IU222VoteMachine,
      `IU222VoteMonotone,
      `IU222VoteSupply,
      `IU222CertifiedVote,
      `IU222DurableVote,
      `IU222SearchVotes,
      `IU222PortCollision,
      `IU222PersistentTag,
      `IU222PortSpectrum,
      `IU222PortEnergy,
      `IU222OrthogonalShift,
      `IU222PairedNorm,
      `IU222CrowdRead,
      `IU222Expansion,
      `IU222Directions,
      `IU222DirectionOrbit,
      `IU222DirectionFlags,
      `IU222DirectionCollapse,
      `IU222DirectionTest,
      `IU222DirectionCoherence,
      `IU222DirectionFree,
      `IU222InternalPartitions,
      `IU222MaximalIndex,
      `IU222IndexFaces,
      `IU222NoSplit,
      `IU222LabelDecision,
      `IU222DirectionComponents,
      `IU222ColumnPulse,
      `IU222GeneratedEdits,
      `IU222LiftedTranslation,
      `IU222UnitTranslations,
      `IU222ComponentAction,
      `IU222LiftedEvents,
      `IU222ComponentSlots,
      `IU222DifferenceTransport,
      `IU222DirectionalProfiles,
      `IU222SystemPrices,
      `IU222ThreeLabels,
      `IU222DyadicLikelihood,
      `IU222LabelMarginal,
      `IU222StripeLikelihood,
      `IU222LikelihoodGrowth,
      `IU222ConsecutiveDigits,
      `IU222LikelihoodPaths,
      `IU222RatioEnvelope,
      `IU222PathWeights,
      `IU222Overshoot,
      `IU222MixedLimit,
      `IU222Staggered,
      `IU222BandTail,
      `IU222ProfileMetric,
      `IU222TraceFlags,
      `IU222TraceMotion,
      `IU222InvariantDistance,
      `IU222SampleAnchors,
      `IU222TwoTapeTest,
      `IU222StraightProfiles,
      `IU222StableGrids,
      `IU222DiffuseComponent,
      `IU222UniformSeparation,
      `IU222ComponentAlternative,
      `IU222FreeResidual,
      `IU222TaggedResidue,
      `IU222SupportCut] do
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
