module

public import SKFockCutoffCompact

@[expose] public section

namespace SKFock

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

noncomputable def encodeFrequency (w : ℝ) : CutInterval :=
  ⟨w^2/(1+w^2), by
    constructor
    · exact div_nonneg (sq_nonneg _) (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      linarith⟩

noncomputable def decodeFrequency (q : CutInterval) : ℝ :=
  Real.sqrt ((q : ℝ)/(1-(q : ℝ)))

theorem encodeFrequency_measurable : Measurable encodeFrequency := by
  apply Measurable.subtype_mk
  change Measurable (fun w : ℝ => w^2/(1+w^2))
  fun_prop

theorem encode_test (x w : ℝ) (hx : 0 < x) :
    cutoffTest x (encodeFrequency w) = w^2/(w^2+x) := by
  unfold cutoffTest encodeFrequency
  dsimp only
  have h₁ : 1+w^2 ≠ 0 := by positivity
  have h₂ : w^2+x ≠ 0 := by positivity
  have h₃ := (cutoff_den_pos hx (encodeFrequency w)).ne'
  change w^2/(1+w^2) + x * (1-w^2/(1+w^2)) ≠ 0 at h₃
  field_simp [h₁,h₂,h₃]
  ring

def cutOne : CutInterval := ⟨1, by simp⟩

theorem cutOne_test (x : ℝ) : cutoffTest x cutOne = 1 := by
  simp [cutoffTest, cutOne]

theorem cutoffTest_nonneg (x : ℝ) (hx : 0 < x) (q : CutInterval) :
    0 ≤ cutoffTest x q := div_nonneg q.property.1 (cutoff_den_pos hx q).le

theorem cutoffTest_le_one (x : ℝ) (hx : 0 < x) (q : CutInterval) :
    cutoffTest x q ≤ 1 := by
  apply (div_le_iff₀ (cutoff_den_pos hx q)).2
  simp only [one_mul]
  linarith [mul_nonneg hx.le (sub_nonneg.mpr q.property.2)]

theorem cutoff_no_infinity_atom (μ : FiniteMeasure CutInterval) (f : ℝ → ℝ)
    (hf : ∀ x, 0 < x → (∫ q, cutoffTest x q ∂(μ : Measure CutInterval)) = f x)
    (hlimInf : Tendsto f atTop (𝓝 0)) : (μ : Measure CutInterval) {cutOne} = 0 := by
  have hle (x : ℝ) (hx : 0 < x) : (μ : Measure CutInterval).real {cutOne} ≤ f x := by
    have hi : (∫ q, ({cutOne} : Set CutInterval).indicator (fun _ : CutInterval => (1 : ℝ)) q ∂(μ : Measure CutInterval)) =
        (μ : Measure CutInterval).real {cutOne} :=
      integral_indicator_one (μ := (μ : Measure CutInterval)) (measurableSet_singleton cutOne)
    rw [← hf x hx, ← hi]
    apply integral_mono
    · exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)
    · apply Integrable.of_bound ((cutoffTest_continuous x hx).aestronglyMeasurable) 1
      exact Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cutoffTest_nonneg x hx q)]
        exact cutoffTest_le_one x hx q
    · intro q
      by_cases hq : q = cutOne
      · subst q
        simp [cutOne_test]
      · rw [Set.indicator_of_notMem (fun h => hq (Set.mem_singleton_iff.mp h))]
        exact cutoffTest_nonneg x hx q
  have hh : (μ : Measure CutInterval).real {cutOne} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlimInf ((eventually_gt_atTop (0 : ℝ)).mono hle)
  have h0 : (μ : Measure CutInterval).real {cutOne} = 0 :=
    hh.antisymm ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)

theorem decodeFrequency_measurable : Measurable decodeFrequency := by
  unfold decodeFrequency
  fun_prop

theorem cutoff_decompactify (μ : FiniteMeasure CutInterval) (f : ℝ → ℝ)
    (hf : ∀ x, 0 < x → (∫ q, cutoffTest x q ∂(μ : Measure CutInterval)) = f x)
    (hlimInf : Tendsto f atTop (𝓝 0)) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0 < w) ∧
      ∀ x, 0 < x → (∫ w, w^2/(w^2+x) ∂σ) = f x := by
  classical
  let good : Set CutInterval := {q | 0 < (q : ℝ) ∧ (q : ℝ) < 1}
  have hg : MeasurableSet good :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  let ν : Measure CutInterval := (μ : Measure CutInterval).restrict good
  let σ := Measure.map decodeFrequency ν
  have hσf : IsFiniteMeasure σ := Measure.isFiniteMeasure_map _ _
  have hσp : ∀ᵐ w ∂σ, 0 < w := by
    apply (ae_map_iff decodeFrequency_measurable.aemeasurable (p := fun w : ℝ => 0 < w)
      (measurableSet_lt measurable_const measurable_id)).mpr
    filter_upwards [ae_restrict_mem hg] with q hq
    unfold decodeFrequency
    exact Real.sqrt_pos.2 (div_pos hq.1 (sub_pos.mpr hq.2))
  have h1 := cutoff_no_infinity_atom μ f hf hlimInf
  have hne : ∀ᵐ q ∂(μ : Measure CutInterval), q ≠ cutOne := by
    apply ae_iff.mpr
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact h1
  refine ⟨σ, hσf, hσp, ?_⟩
  intro x hx
  have hd (q : CutInterval) (hq : q ∈ good) :
      (decodeFrequency q)^2/((decodeFrequency q)^2+x) = cutoffTest x q := by
    have hq₁ : 0 < 1 - (q : ℝ) := sub_pos.2 hq.2
    have hq₀ : 0 < (q : ℝ) := hq.1
    rw [decodeFrequency, Real.sq_sqrt (div_nonneg hq₀.le hq₁.le), cutoffTest]
    have h₁ := (cutoff_den_pos hx q).ne'
    have h₂ : (q : ℝ)/(1-(q : ℝ))+x ≠ 0 := (add_pos (div_pos hq₀ hq₁) hx).ne'
    field_simp [hq₁.ne', h₁, h₂]
  calc
    _ = ∫ q, (decodeFrequency q)^2/((decodeFrequency q)^2+x) ∂ν := by
      apply integral_map decodeFrequency_measurable.aemeasurable
      exact (show Measurable (fun w : ℝ => w^2/(w^2+x)) from by fun_prop).aestronglyMeasurable
    _ = ∫ q, cutoffTest x q ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hg] with q hq
      exact hd q hq
    _ = ∫ q, cutoffTest x q ∂(μ : Measure CutInterval) := by
      rw [← integral_indicator hg]
      apply integral_congr_ae
      filter_upwards [hne] with q hq
      by_cases h0 : (q : ℝ) = 0
      · simp [cutoffTest, h0, Set.indicator_apply]
      · have hq₁ : (q : ℝ) < 1 := by
          apply lt_of_le_of_ne q.property.2
          intro he
          exact hq (Subtype.ext he)
        exact Set.indicator_of_mem (show q ∈ good from ⟨lt_of_le_of_ne q.property.1 (Ne.symm h0), hq₁⟩) _
    _ = f x := hf x hx

/-- Compact cutoff passage for a bounded sequence of actual Stieltjes laws.
Only no high-frequency constant in the limiting response and pointwise
positive-axis convergence are needed. -/
theorem cutoff_passage (σs : ℕ → FiniteMeasure ℝ) (B : ℝ≥0)
    (hB : ∀ n, (σs n).mass ≤ B) (f : ℝ → ℝ)
    (hf : ∀ x, 0 < x →
      Tendsto (fun n => ∫ w, w^2/(w^2+x) ∂(σs n : Measure ℝ)) atTop (𝓝 (f x)))
    (hlimInf : Tendsto f atTop (𝓝 0)) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0 < w) ∧
      ∀ x, 0 < x → (∫ w, w^2/(w^2+x) ∂σ) = f x := by
  let ν (n : ℕ) := (σs n).map encodeFrequency
  have hν (n : ℕ) : (ν n).mass ≤ B := (FiniteMeasure.mass_map_le (μ := σs n) encodeFrequency_measurable.aemeasurable).trans (hB n)
  have hi (x : ℝ) (hx : 0 < x) (n : ℕ) :
      (∫ q, cutoffTest x q ∂(ν n : Measure CutInterval)) = ∫ w, w^2/(w^2+x) ∂(σs n : Measure ℝ) := by
    rw [show (ν n : Measure CutInterval) = Measure.map encodeFrequency (σs n : Measure ℝ) by rfl,
      integral_map encodeFrequency_measurable.aemeasurable
        (cutoffTest_continuous x hx).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => encode_test x w hx)
  obtain ⟨μ, _, hμ⟩ := cutoff_compactified_tests ν B hν f (fun x hx => by simpa only [hi x hx] using hf x hx)
  exact cutoff_decompactify μ f hμ hlimInf

end SKFock

#print axioms SKFock.cutoff_decompactify
#print axioms SKFock.cutoff_passage
