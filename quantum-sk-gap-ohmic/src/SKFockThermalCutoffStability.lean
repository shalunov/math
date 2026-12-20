module

public import SKFockRingCutoffStability
public import SKFockFoldedCutoffLimit

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology

/-- For genuine common-ring Feynman--Kac realizations the physical spin
correlations inherit the beta-uniform bare-oscillator L¹ error, multiplied by
the square of a common susceptibility bound. No current ingredients are
assumed here. This does not identify any ground-state spin path by itself. -/
theorem original_thermal_cutoff_ring_stability
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hpos : ∀ᵐ w ∂μ, 0<w)
    (hχ : Integrable (fun w => 2/w) μ) {Γ : ℝ} (hg : 0<Γ)
    (J : ℝ → SK.Kern) (L : ℝ → ℕ → SK.Kern)
    (gHigh : ℝ → ℝ → ℝ) (gLow : ℝ → ℕ → ℝ → ℝ)
    (FKHigh : ∀ β, 0<β → SK.ActualTerminal.PhysicalCutoffRing Γ β (J β)
      (thermalSpectralBare μ β) (gHigh β))
    (FKLow : ∀ β, 0<β → ∀ n, SK.ActualTerminal.PhysicalCutoffRing Γ β (L β n)
      (thermalCutoffBare μ β n) (gLow β n))
    (M : ℝ) (hM : 0≤M)
    (χHigh : ∀ β, 0<β → 0≤(∫ t in 0..β, gHigh β t) ∧ (∫ t in 0..β, gHigh β t)≤M)
    (χLow : ∀ β, 0<β → ∀ n,
      0≤(∫ t in 0..β, gLow β n t) ∧ (∫ t in 0..β, gLow β n t)≤M) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ β, 0<β → ∀ n,
      (∫ t in 0..β, |gHigh β t-gLow β n t|) ≤ M^2 * e n := by
  obtain ⟨e,he,heRing⟩ := thermalCutoffBare_L1_uniform_in_beta μ hpos hχ
  refine ⟨e,he,?_⟩
  intro β hb n
  have ord (t : ℝ) := (thermalCutoffBare_order μ hpos hχ hb n t).2
  have hx := SK.ActualTerminal.original_ring_bath_cutoff_lipschitz hg hb
    (FKHigh β hb) (FKLow β hb n) ord
  have heEq : (∫ t in 0..β, thermalSpectralBare μ β t-thermalCutoffBare μ β n t)=e n := by
    rw [← heRing β hb n]
    apply intervalIntegral.integral_congr
    intro t _
    exact (abs_of_nonneg (sub_nonneg.mpr (ord t))).symm
  have hePos : 0≤e n := by
    rw [← heRing β hb n]
    exact intervalIntegral.integral_nonneg hb.le (fun _ _ => abs_nonneg _)
  rw [heEq] at hx
  refine hx.trans ?_
  apply mul_le_mul_of_nonneg_right _ hePos
  rw [pow_two]
  exact mul_le_mul (χLow β hb n).2 (χHigh β hb).2 (χHigh β hb).1 hM

end SKFock

#print axioms SKFock.original_thermal_cutoff_ring_stability
