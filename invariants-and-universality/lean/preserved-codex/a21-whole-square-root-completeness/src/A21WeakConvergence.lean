import A21Weak
import Mathlib.MeasureTheory.Measure.Regular

open Set Filter MeasureTheory
open scoped ENNReal Topology symmDiff
noncomputable section
namespace A21Weak

variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem tendsto_shell {K : Set X} (hK : IsClosed K) :
    Tendsto (fun r => μ (Metric.cthickening r K \ K)) (𝓝 0) (𝓝 0) := by
  have h := tendsto_measure_cthickening_of_isClosed
    (μ := μ) ⟨1, zero_lt_one, measure_ne_top _ _⟩ hK
  have hs := ENNReal.Tendsto.sub h tendsto_const_nhds (b := μ K)
    (Or.inl (measure_ne_top _ _))
  simp only [tsub_self] at hs
  simpa only [measure_sdiff (Metric.self_subset_cthickening K) hK.measurableSet.nullMeasurableSet
    (measure_ne_top μ K)] using hs

theorem tendsto_closed_error {l : Filter I} {f : I → X → X} {g : X → X}
    (hf : ∀ i, MeasurePreserving (f i) μ μ) (hg : MeasurePreserving g μ μ)
    (hu : ∀ r > 0, ∀ᶠ i in l, ∀ x, dist (f i x) (g x) ≤ r)
    {K : Set X} (hK : IsClosed K) :
    Tendsto (fun i => μ ((f i ⁻¹' K) ∆ (g ⁻¹' K))) l (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim, ?_⟩
  intro b hb
  have ht := tendsto_shell (μ := μ) hK
  have hadd := ht.add ht
  simp only [zero_add] at hadd
  have hh := hadd.eventually (gt_mem_nhds hb)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hh
  have hball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (half_pos hδ).le]
    linarith
  filter_upwards [hu (δ / 2) (half_pos hδ)] with i hi
  exact lt_of_le_of_lt (radius_error μ (hf i) hg hK hi) (hsub hball)

theorem tendsto_weak_error [Measure.InnerRegularCompactLTTop μ] {l : Filter I}
    {f : I → X → X} {g : X → X}
    (hf : ∀ i, MeasurePreserving (f i) μ μ) (hg : MeasurePreserving g μ μ)
    (hu : ∀ r > 0, ∀ᶠ i in l, ∀ x, dist (f i x) (g x) ≤ r)
    {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun i => μ ((f i ⁻¹' A) ∆ (g ⁻¹' A))) l (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim, ?_⟩
  intro b hb
  have hhalf : 0 < b/2 := ENNReal.half_pos hb.ne'
  have hquarter : 0 < (b/2)/2 := ENNReal.half_pos hhalf.ne'
  obtain ⟨K,hKA,hK,hsmall⟩ := hA.exists_isCompact_sdiff_lt
    (measure_ne_top μ A) hquarter.ne'
  have hKb := hK.isClosed
  have he := (tendsto_closed_error hf hg hu hKb).eventually (gt_mem_nhds hhalf)
  have hAK : A ∆ K = A \ K := by
    rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr hKA, union_empty]
  have hKA' : K ∆ A = A \ K := by rw [symmDiff_comm, hAK]
  have hmeas : MeasurableSet (A \ K) := hA.diff hKb.measurableSet
  filter_upwards [he] with i hi
  have hferr : μ ((f i ⁻¹' A) ∆ (f i ⁻¹' K)) = μ (A \ K) := by
    change μ (f i ⁻¹' (A ∆ K)) = _
    rw [hAK, (hf i).measure_preimage hmeas.nullMeasurableSet]
  have hgerr : μ ((g ⁻¹' K) ∆ (g ⁻¹' A)) = μ (A \ K) := by
    change μ (g ⁻¹' (K ∆ A)) = _
    rw [hKA', hg.measure_preimage hmeas.nullMeasurableSet]
  calc
    _ ≤ μ ((f i ⁻¹' A) ∆ (f i ⁻¹' K)) + μ ((f i ⁻¹' K) ∆ (g ⁻¹' K)) +
          μ ((g ⁻¹' K) ∆ (g ⁻¹' A)) := by
            apply (measure_symmDiff_le (f i ⁻¹' A) (g ⁻¹' K) (g ⁻¹' A)).trans
            exact add_le_add (measure_symmDiff_le (f i ⁻¹' A) (f i ⁻¹' K) (g ⁻¹' K)) le_rfl
    _ < ((b/2)/2 + b/2) + (b/2)/2 := by
      rw [hferr,hgerr]
      exact ENNReal.add_lt_add (ENNReal.add_lt_add hsmall hi) hsmall
    _ = b := by
      rw [add_right_comm, ENNReal.add_halves, ENNReal.add_halves]

end A21Weak

