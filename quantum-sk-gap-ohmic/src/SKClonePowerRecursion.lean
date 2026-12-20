module
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace SK

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem clone_integral_strict_positive {R : Ω→ℝ} (hR : ∀ x,0<R x)
    (hI : Integrable R μ) : 0<(∫ x,R x ∂μ) := by
  apply (integral_pos_iff_support_of_nonneg (fun x=>(hR x).le) hI).mpr
  have h : Function.support R=Set.univ := by
    ext x
    simp [(hR x).ne']
  simp [h]

/-- Exact θ-twist versus zero-twist log ratio at a common or
    independent nonzero-mass clone tree node. The identity giving
    the zero-test tilted conditional measure is kept separate.
    Unlike a derivative route, this works at any real θ. -/
theorem clone_log_power_mean {R : Ω→ℝ} (hR : ∀ x,0<R x)
    (hI : Integrable R μ) {m : ℝ} (hm : 0<m) (hm1 : m≤1)
    (hP : Integrable (fun x=>R x ^ m) μ) :
    Real.log (∫ x,R x ^ m ∂μ)/m ≤ Real.log (∫ x,R x ∂μ) := by
  have hp : 0<(∫ x,R x ∂μ) := clone_integral_strict_positive hR hI
  have hpp : 0<(∫ x,R x ^ m ∂μ) :=
    clone_integral_strict_positive (fun x=>Real.rpow_pos_of_pos (hR x) _) hP
  have hc : ContinuousOn (fun r : ℝ=>r^m) (Ici 0) :=
    (Real.continuous_rpow_const hm.le).continuousOn
  have hj := (Real.concaveOn_rpow hm.le hm1).le_map_integral hc isClosed_Ici
    (Eventually.of_forall fun x=>(hR x).le) hI hP
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ Real.log ((∫ x,R x ∂μ)^m) := Real.log_le_log hpp hj
    _ = Real.log (∫ x,R x ∂μ)*m := by rw [Real.log_rpow hp,mul_comm]

/-- The zero-mass endpoint has the same ratio principle, with
    geometric mean instead of a positive power. -/
theorem clone_log_geometric_mean {R : Ω→ℝ} (hR : ∀ x,0<R x)
    (hI : Integrable R μ) (hL : Integrable (fun x=>Real.log (R x)) μ) :
    (∫ x,Real.log (R x) ∂μ) ≤ Real.log (∫ x,R x ∂μ) := by
  have hx : (fun x=>Real.exp (Real.log (R x))) = R := funext fun x=>Real.exp_log (hR x)
  have he : Integrable (fun x=>Real.exp (Real.log (R x))) μ := by rw [hx]; exact hI
  have hp : 0<(∫ x,R x ∂μ) := clone_integral_strict_positive hR hI
  apply Real.exp_le_exp.mp
  rw [Real.exp_log hp]
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _=>mem_univ _) hL he
  rwa [hx] at h

theorem clone_test_hoeffding {B : Ω→ℝ} (hB : AEMeasurable B μ)
    (hb : ∀ᵐ x ∂μ,B x∈Icc (-1:ℝ) 1) (θ : ℝ) :
    (∫ x,Real.exp (θ*B x) ∂μ) ≤
      Real.exp (θ*(∫ x,B x ∂μ)+θ^2/2) := by
  have hh := (hasSubgaussianMGF_of_mem_Icc hB hb).mgf_le θ
  simp only [mgf,mul_sub,Real.exp_sub,integral_div] at hh
  have hc : ((‖(1:ℝ)-(-1)‖₊/2)^2 : ℝ≥0)=1 := by norm_num
  rw [hc,NNReal.coe_one,one_mul] at hh
  have e := (div_le_iff₀ (Real.exp_pos (θ*(∫ x,B x ∂μ)))).mp hh
  refine e.trans_eq ?_
  rw [← Real.exp_add,add_comm]

/-- Exact R102 log recursion comparison after changing to its
    unperturbed normalized tilted child law. The mass m affects
    this tilt on f₀; no tilt on f₁ is substituted. -/
theorem clone_log_step_zero_test_tilt (f₀ f₁ : Ω→ℝ) {m : ℝ} (hm : 0<m) (hM : m≤1)
    (h₀ : Integrable (fun x=>Real.exp (m*f₀ x)) μ)
    (h₁ : Integrable (fun x=>Real.exp (m*f₁ x)) μ)
    (hrel : Integrable (fun x=>Real.exp (m*f₀ x+(f₁ x-f₀ x))) μ) :
    Real.log (∫ x,Real.exp (m*f₁ x) ∂μ)/m -
      Real.log (∫ x,Real.exp (m*f₀ x) ∂μ)/m ≤
      Real.log (∫ x,Real.exp (f₁ x-f₀ x) ∂(μ.tilted (fun x=>m*f₀ x))) := by
  let ν := μ.tilted (fun x=>m*f₀ x)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted h₀
  let R := fun x=>Real.exp (f₁ x-f₀ x)
  have hI : Integrable R ν := by
    apply (integrable_tilted_iff h₀ _).mpr
    simpa only [smul_eq_mul,R,Real.exp_add] using hrel
  have hP : Integrable (fun x=>R x ^ m) ν := by
    apply (integrable_tilted_iff h₀ _).mpr
    have e : (fun x=>Real.exp (m*f₀ x) • (R x ^ m)) = fun x=>Real.exp (m*f₁ x) := by
      funext x
      simp only [smul_eq_mul,R,← Real.exp_mul,← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact h₁
  have r := clone_log_power_mean (μ:=ν) (R:=R) (fun x=>Real.exp_pos _) hI hm hM hP
  have hp₀ := clone_integral_strict_positive (fun x=>Real.exp_pos (m*f₀ x)) h₀
  have hp₁ := clone_integral_strict_positive (fun x=>Real.exp_pos (m*f₁ x)) h₁
  have e : (∫ x,R x ^ m ∂ν) =
      (∫ x,Real.exp (m*f₁ x) ∂μ)/(∫ x,Real.exp (m*f₀ x) ∂μ) := by
    simp only [R,← Real.exp_mul,ν,integral_exp_tilted,Pi.add_apply]
    congr 2
    funext x
    congr 1
    ring
  rw [e,Real.log_div hp₁.ne' hp₀.ne',sub_div] at r
  exact r

end SK
end
end
#print axioms SK.clone_log_power_mean
#print axioms SK.clone_log_geometric_mean
#print axioms SK.clone_test_hoeffding

#print axioms SK.clone_log_step_zero_test_tilt
