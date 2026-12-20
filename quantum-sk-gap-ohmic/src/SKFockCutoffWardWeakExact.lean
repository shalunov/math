module

public import SKFockCutoffThirdMoment
public import SKCutoffWardWeakPower

@[expose] public section

namespace SKFock

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def CutoffGround.gibbsMixProbability {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) : ProbabilityMeasure ℝ :=
  ⟨b.gibbsMixLaw,b.gibbsMixLaw_probability⟩

/-- The exact Ward value survives any genuine weak cluster of the literal
oscillator-cutoff physical ground Gibbs measures. Nothing is assumed about
uniform integrability, mode occupation, zero-mass or force smoothness.
The weak limit identifying the canonical physical lag is a separate input. -/
theorem original_cutoff_weak_second_ward_exact (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ)
    {Γ : ℝ} (b : ∀ n, CutoffGround μ Γ n) (φ : ℕ → ℕ)
    {ν : ProbabilityMeasure ℝ}
    (hWeak : Tendsto (fun j => (b (φ j)).gibbsMixProbability) atTop (𝓝 ν))
    (hCap : (∫⁻ w, ENNReal.ofReal (w^2) ∂(ν : Measure ℝ)) ≤ ENNReal.ofReal (4*Γ^2)) :
    (∫⁻ w, ENNReal.ofReal (w^2) ∂(ν : Measure ℝ)) = ENNReal.ofReal (4*Γ^2) := by
  have hχ0 : 0≤∫ w, 2/w ∂μ :=
    integral_nonneg_of_ae (hpos.mono fun w hw => div_nonneg (by norm_num) hw.le)
  have h := weak_limit_exact_lower_abs_moment 2 hWeak (4*Γ^2)
    (8*Γ^2*(|Γ|+∫ w, 2/w ∂μ)) (by positivity) (by positivity)
    (fun j => by
      change (∫⁻ w, ENNReal.ofReal (|w|^2) ∂(b (φ j)).gibbsMixLaw)=_
      simpa only [sq_abs] using (b (φ j)).gibbsMixLaw_ward_exact)
    (fun j => (b (φ j)).gibbsMixLaw_third_cutoff_cap hpos hχ)
    (by simpa only [sq_abs] using hCap)
  simpa only [sq_abs] using h

end SKFock

#print axioms SKFock.original_cutoff_weak_second_ward_exact
