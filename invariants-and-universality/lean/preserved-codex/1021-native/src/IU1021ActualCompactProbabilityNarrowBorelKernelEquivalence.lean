module

public import PrintedSeparateAccuracies

@[expose] public section
open Function MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal MeasureTheory Topology BoundedContinuousFunction

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.SimultaneousImprovement
open ProbabilityTheory

noncomputable section

variable {A W : Type*} [MeasurableSpace A]
  [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]

/-- On the actual narrowly compact law body, evaluations on all Borel
events generate its narrow Borel sigma-algebra. The uncountable product
test space is used only for finite cylinders; its Borel sigma-algebra
is never identified with its product sigma-algebra. -/
theorem compactProbabilityBody_narrowBorel_iff_events_1021
    (F : Set (ProbabilityMeasure W)) (hF : IsCompact F) (f : A → F) :
    @Measurable A F _ (borel F) f ↔
      ∀ C : Set W, MeasurableSet C → Measurable (fun a => ((f a).val : Measure W) C) := by
  classical
  constructor
  · intro hf C hC
    have hVal : @Measurable F (ProbabilityMeasure W) (borel F) (borel _) Subtype.val := by
      let _ : MeasurableSpace F := borel F
      let _ : BorelSpace F := ⟨rfl⟩
      let _ : MeasurableSpace (ProbabilityMeasure W) := borel _
      let _ : BorelSpace (ProbabilityMeasure W) := ⟨rfl⟩
      exact continuous_subtype_val.measurable
    exact (measurable_probability_eval hC).comp (hVal.comp hf)
  · intro h
    let eval (q : F) (g : W →ᵇ ℝ≥0) : ℝ≥0∞ := ∫⁻ x, g x ∂(q.val : Measure W)
    have hTEq : (inferInstance : TopologicalSpace F) =
        TopologicalSpace.induced eval inferInstance := by
      apply le_antisymm
      · exact (continuous_pi fun g =>
          (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction g).comp
            continuous_subtype_val).le_induced
      · have hv : @Continuous F (ProbabilityMeasure W)
            (TopologicalSpace.induced eval inferInstance) _ Subtype.val := by
          let : TopologicalSpace F := TopologicalSpace.induced eval inferInstance
          have he : Continuous eval := continuous_induced_dom
          apply ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.mpr
          intro g
          exact (continuous_apply g).comp he
        change _ ≤ TopologicalSpace.induced (Subtype.val : F → ProbabilityMeasure W) inferInstance
        exact hv.le_induced
    let cyl : Set (Set ((W →ᵇ ℝ≥0) → ℝ≥0∞)) :=
      {U | ∃ (s : (W →ᵇ ℝ≥0) → Set ℝ≥0∞) (i : Finset (W →ᵇ ℝ≥0)),
        (∀ g ∈ i, IsOpen (s g)) ∧ U = Set.pi ↑i s}
    have hTop : (inferInstance : TopologicalSpace F) =
        TopologicalSpace.generateFrom (Set.preimage eval '' cyl) := by
      rw [hTEq]
      change TopologicalSpace.induced eval
          (inferInstance : TopologicalSpace ((W →ᵇ ℝ≥0) → ℝ≥0∞)) = _
      rw [pi_eq_generateFrom, induced_generateFrom_eq]
    let : CompactSpace F := isCompact_iff_compactSpace.1 hF
    let : PseudoMetricSpace F := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F
    let : SecondCountableTopology F := EMetric.secondCountable_of_sigmaCompact F
    have hB : borel F = MeasurableSpace.generateFrom (Set.preimage eval '' cyl) :=
      borel_eq_generateFrom_of_subbasis hTop
    have hLaw : Measurable (fun a => ((f a).val : Measure W)) :=
      Measure.measurable_of_measurable_coe _ h
    have hEval : Measurable (eval ∘ f) := measurable_pi_iff.mpr fun g =>
      (Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp g.continuous.measurable)).comp hLaw
    change @Measurable A F _ (borel F) f
    rw [hB]
    apply measurable_iff_le_map.mpr
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨_, ⟨s, i, hs, rfl⟩, rfl⟩
    change MeasurableSet ((eval ∘ f) ⁻¹' Set.pi (↑i) s)
    exact hEval (MeasurableSet.pi i.countable_toSet (fun g hg => (hs g hg).measurableSet))

/-- Box the actual kernel as a map into the original compact probability
body. The chosen proof of total mass one has no effect on the law. -/
def assignmentNarrowBox_1021 (E : Setoid A) (Q : Set (Measure W))
    (hProb : ∀ q ∈ Q, q univ = 1) (c : Assignment E Q) (a : A) :
    {q : ProbabilityMeasure W | (q : Measure W) ∈ Q} :=
  ⟨⟨c.law a, ⟨hProb _ (c.valid a)⟩⟩, c.valid a⟩

theorem assignmentNarrowBox_measurable_1021 (E : Setoid A) (Q : Set (Measure W))
    (hProb : ∀ q ∈ Q, q univ = 1) (c : Assignment E Q)
    (hQ : IsCompact {q : ProbabilityMeasure W | (q : Measure W) ∈ Q}) :
    @Measurable A {q : ProbabilityMeasure W | (q : Measure W) ∈ Q} _ (borel _)
      (assignmentNarrowBox_1021 E Q hProb c) := by
  apply (compactProbabilityBody_narrowBorel_iff_events_1021 _ hQ _).2
  intro C hC
  exact (Measure.measurable_coe hC).comp c.law.measurable

theorem assignmentNarrowBox_invariant_1021 (E : Setoid A) (Q : Set (Measure W))
    (hProb : ∀ q ∈ Q, q univ = 1) (c : Assignment E Q)
    {a b : A} (hab : E.r a b) :
    assignmentNarrowBox_1021 E Q hProb c a = assignmentNarrowBox_1021 E Q hProb c b :=
  Subtype.ext (Subtype.ext (c.invariant hab))

/-- Conversely convert a Borel map into the same body into the actual
kernel-based assignment used by the public quotient schedule. -/
def narrowBoxAssignment_1021 (E : Setoid A) (Q : Set (Measure W))
    (hQ : IsCompact {q : ProbabilityMeasure W | (q : Measure W) ∈ Q})
    (f : A → {q : ProbabilityMeasure W | (q : Measure W) ∈ Q})
    (hf : @Measurable A {q : ProbabilityMeasure W | (q : Measure W) ∈ Q} _ (borel _) f)
    (hInv : ∀ ⦃a b⦄, E.r a b → f a = f b) : Assignment E Q where
  law := ⟨fun a => ((f a).val : Measure W), Measure.measurable_of_measurable_coe _
    ((compactProbabilityBody_narrowBorel_iff_events_1021 _ hQ f).1 hf)⟩
  valid a := (f a).property
  invariant := by
    intro a b hab
    exact congrArg (fun q : {q : ProbabilityMeasure W | (q : Measure W) ∈ Q} =>
      (q.val : Measure W)) (hInv hab)

end

end InvariantsUniversality.InvariantChoice.Concentration1021
