module
public import StrictChartStokes15
public import StrictWirtinger15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure Module
namespace EAC.ResultI.StrictCone
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [IsAddHaarMeasure μ]

theorem compact_integrable_mul_local {f g : E → ℂ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) : Integrable (fun x => f x * g x) μ := by
  have hcont : Continuous (fun x => f x * g x) := by
    apply continuous_iff_continuousAt.mpr; intro x
    by_cases h : x ∈ tsupport f
    · exact hc.continuousAt.mul (hg x h)
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      rw [show f y = 0 from hy,zero_mul]
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.mul_right hs)

theorem compact_local_parts (ψ f : E → ℂ) (v : E) (t : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) (hf : ∀ x ∈ tsupport ψ, ContDiffAt ℝ 1 f x) :
    ∫ x, ψ x * fderiv ℝ f x v ∂μ = -∫ x, fderiv ℝ ψ x v * f x ∂μ := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact compact_integrable_mul_local ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (t.fderiv_apply (𝕜:=ℝ) v) (fun x hx => (hf x (tsupport_fderiv_apply_subset ℝ v hx)).continuousAt)
  · exact compact_integrable_mul_local hψ.continuous t (fun x hx =>
      ((hf x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
  · exact compact_integrable_mul_local hψ.continuous t (fun x hx => (hf x hx).continuousAt)
  · exact fun x _ => hψ.differentiable (by simp) x
  · exact fun x hx => (hf x hx).differentiableAt (by simp)

theorem compact_wirtinger_parts {d : ℕ} {ν : Measure (Vec d)} [IsAddHaarMeasure ν]
    (ψ f : Vec d → ℂ) (v : Vec d) (t : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) (hf : ∀ x ∈ tsupport ψ, ContDiffAt ℝ 1 f x) :
    ∫ x, ψ x * dZ f x v ∂ν = -∫ x, dZ ψ x v * f x ∂ν := by
  have a (w : Vec d) : Integrable (fun x => ψ x * fderiv ℝ f x w) ν :=
    compact_integrable_mul_local hψ.continuous t (fun x hx =>
      ((hf x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
  have b (w : Vec d) : Integrable (fun x => fderiv ℝ ψ x w * f x) ν :=
    compact_integrable_mul_local ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (t.fderiv_apply (𝕜:=ℝ) w) (fun x hx => (hf x (tsupport_fderiv_apply_subset ℝ w hx)).continuousAt)
  have left (x) : ψ x * dZ f x v = (ψ x * fderiv ℝ f x v - Complex.I * (ψ x * fderiv ℝ f x (Complex.I • v)))/2 := by
    unfold dZ; ring
  have right (x) : dZ ψ x v * f x = (fderiv ℝ ψ x v * f x - Complex.I * (fderiv ℝ ψ x (Complex.I • v) * f x))/2 := by
    unfold dZ; ring
  simp_rw [left,right,integral_div]
  rw [integral_sub (a v) ((a _).const_mul _), integral_sub (b v) ((b _).const_mul _)]
  simp_rw [integral_const_mul,compact_local_parts ψ f _ t hψ hf]
  ring

end EAC.ResultI.StrictCone
end
