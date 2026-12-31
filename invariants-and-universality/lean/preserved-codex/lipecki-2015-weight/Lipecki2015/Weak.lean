import Lipecki2015.Multiplier
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ ν : Measure X} {p : S → X} {b : X → ℝ≥0∞} {v w : Measure S}

variable [TopologicalSpace Y] {P Q : Y → Measure S} [∀ i, IsFiniteMeasure (P i)]
  [∀ i, IsFiniteMeasure (Q i)]

/-- All real linear functionals bounded with respect to the variation norm. -/
def BanachWeak (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] : Prop :=
  ∀ (L : SignedMeasure S →ₗ[ℝ] ℝ) (C : ℝ), 0 ≤ C →
    (∀ s, |L s| ≤ C * s.totalVariation.real univ) →
      Continuous fun i => L (P i).toSignedMeasure

theorem Change.banachWeak [IsFiniteMeasure ν] (h : Change μ ν b)
    (hp : Measurable p) (m : ∀ i, (P i).map p = μ)
    (e : ∀ i, Q i = (P i).withDensity (b ∘ p)) (c : BanachWeak P) : BanachWeak Q := by
  intro L C hc hL
  have a (n : ℕ) : Continuous fun i => L (capped b p n (P i)) := by
    have f := c (L.comp (cutOp b p n)) (C * n) (mul_nonneg hc (by positivity)) fun s => by
      rw [LinearMap.comp_apply,mul_assoc]
      exact (hL _).trans (mul_le_mul_of_nonneg_left (cutOp_norm _ _ _ _) hc)
    simpa only [LinearMap.comp_apply,cutOp_pos] using f
  have t : Tendsto (fun n => C * (tail μ b n).toReal) atTop (𝓝 0) := by
    have u := (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ∞ by simp)).comp
      (tail_zero h.measurable h.int)
    simpa only [Function.comp_def,ENNReal.toReal_zero,mul_zero] using
      (tendsto_const_nhds (x := C)).mul u
  apply continuous_of_uniform_approx_of_continuous
  intro U hu
  obtain ⟨ε,hε,d⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨n,hn⟩ := (t.eventually (eventually_lt_nhds hε)).exists
  refine ⟨_,a n,fun i => d ?_⟩
  change dist (L (Q i).toSignedMeasure) (L (capped b p n (P i))) < ε
  rw [Real.dist_eq,← map_sub]
  apply (hL _).trans_lt
  let := h.image_finite hp (m i)
  let := cut_finite (P i) b p n
  have qe := Measure.toSignedMeasure_congr (e i)
  unfold capped
  rwa [measureReal_def,qe,truncate_norm hp (m i) h.measurable h.int n]

theorem Change.banachWeak_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Change μ ν b)
    (hp : Measurable p) (m : ∀ i, (P i).map p = μ)
    (e : ∀ i, Q i = (P i).withDensity (b ∘ p)) : BanachWeak P ↔ BanachWeak Q := by
  refine ⟨h.banachWeak hp m e,h.symm.banachWeak hp ?_ ?_⟩
  · intro i
    rw [e]
    exact h.marginal hp (m i)
  · intro i
    rw [e,h.undo hp (m i)]

end Lipecki2015
