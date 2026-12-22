module
public import StrictClosedLogForms15
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure Module
namespace EAC.ResultI.StrictCone
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- Distributional integration by parts for arbitrary smooth coefficients and
a compact test, with no boundary or decay premise on the coefficient. -/
theorem compact_test_parts (ψ f : E → ℂ) (v : E) (t : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) (hf : ContDiff ℝ 1 f) :
    ∫ x, ψ x * fderiv ℝ f x v ∂μ = -∫ x, fderiv ℝ ψ x v * f x ∂μ := by
  have dc {g : E → ℂ} (h : ContDiff ℝ 1 g) :
      Continuous (fun x => fderiv ℝ g x v) :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((dc hψ).mul hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (t.fderiv_apply (𝕜 := ℝ) v))
  · exact (hψ.continuous.mul (dc hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right t)
  · exact (hψ.continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right t)
  · exact fun x _ => hψ.differentiable (by simp) x
  · exact fun x _ => hf.differentiable (by simp) x

/-- The exterior derivative of a complex-valued real form acts weakly on
a compactly supported test with precisely the signed boundary terms. -/
theorem compact_test_stokes (ψ : E → ℂ) (ω : E → E [⋀^Fin m]→L[ℝ] ℂ)
    (v : Fin (m+1) → E) (t : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) (hω : ContDiff ℝ 1 ω) :
    ∫ x, ψ x * extDeriv ω x v ∂μ =
      -∑ i, (-1 : ℂ)^i.val * ∫ x, fderiv ℝ ψ x (v i) * ω x (i.removeNth v) ∂μ := by
  let g (i : Fin (m+1)) (x : E) := ω x (i.removeNth v)
  have hg (i) : ContDiff ℝ 1 (g i) :=
    (ContinuousAlternatingMap.apply ℝ E ℂ (i.removeNth v)).contDiff.comp hω
  have it (i) : Integrable (fun x => ψ x * fderiv ℝ (g i) x (v i)) μ :=
    (hψ.continuous.mul (((hg i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right t)
  calc
    _ = ∫ x, ∑ i, (-1 : ℂ)^i.val * (ψ x * fderiv ℝ (g i) x (v i)) ∂μ := by
      congr 1; funext x
      rw [extDeriv_apply (hω.differentiable (by simp) x), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [g,smul_eq_mul,Int.cast_pow] <;> ring
    _ = ∑ i, (-1 : ℂ)^i.val * ∫ x, ψ x * fderiv ℝ (g i) x (v i) ∂μ := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · exact fun i _ => (it i).const_mul _
    _ = _ := by
      simp_rw [compact_test_parts ψ _ _ t hψ (hg _)]
      simp [g,Finset.sum_neg_distrib]

end EAC.ResultI.StrictCone
end
