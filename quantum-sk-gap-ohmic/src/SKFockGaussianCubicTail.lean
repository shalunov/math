module

public import SKFockCubicGaussianMoment

@[expose] public section

namespace SKFock

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- Uniform removal of bounded clipping for the physical cubic field.
The mean and variance bounds may depend on the fixed bath, but not on
inverse temperature or on the actual conditioned spin trajectory. -/
theorem gaussian_absolute_cubic_tail (m : ℝ) (v : ℝ≥0) {χ V R : ℝ}
    (hm : |m|≤χ) (hv : (v:ℝ)≤V) (hR : 0<R) :
    (∫ x, if R < |x| then |x|^3 else 0 ∂gaussianReal m v) ≤
      48*Real.exp (χ+V/2)/R := by
  let μ := gaussianReal m v
  have hExp (s : ℝ) : Integrable (fun x : ℝ=>Real.exp (s*x)) μ :=
    integrable_exp_mul_gaussianReal _
  have hE₁ : Integrable (fun x : ℝ=>Real.exp x) μ := by
    simpa only [one_mul] using hExp 1
  have hE₂ : Integrable (fun x : ℝ=>Real.exp (-x)) μ := by
    simpa only [neg_one_mul] using hExp (-1)
  have h3 : Integrable (fun x : ℝ=>|x|^3) μ := by
    have h := integrable_pow_of_mem_interior_integrableExpSet (X:=fun x : ℝ=>x)
      (μ:=μ) (by simp [μ]) (3:ℕ)
    simpa only [abs_pow] using h.abs
  have ht : Integrable (fun x : ℝ=>if R < |x| then |x|^3 else 0) μ := by
    let P := {x : ℝ | R < |x|}
    have hp : MeasurableSet P := measurableSet_lt measurable_const (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable
    exact h3.indicator hp
  have hu : Integrable (fun x : ℝ=>(24/R)*(Real.exp x+Real.exp (-x))) μ :=
    (hE₁.add hE₂).const_mul _
  have hp (x : ℝ) : (if R < |x| then |x|^3 else 0) ≤ (24/R)*(Real.exp x+Real.exp (-x)) := by
    by_cases hx : R < |x|
    · rw [if_pos hx]
      have h4 := Real.pow_div_factorial_le_exp (|x|) (abs_nonneg x) 4
      norm_num at h4
      have he : Real.exp |x| ≤ Real.exp x+Real.exp (-x) := by
        by_cases hn : 0≤x
        · rw [abs_of_nonneg hn]
          linarith [Real.exp_pos (-x)]
        · rw [abs_of_neg (lt_of_not_ge hn)]
          linarith [Real.exp_pos x]
      have hA : |x|^3*R≤|x|^4 := by
        nlinarith only [mul_le_mul_of_nonneg_left hx.le (pow_nonneg (abs_nonneg x) 3)]
      rw [show (24/R)*(Real.exp x+Real.exp (-x))=(24*(Real.exp x+Real.exp (-x)))/R by ring]
      apply (le_div_iff₀ hR).mpr
      linarith
    · rw [if_neg hx]
      positivity
  calc
    _ ≤ ∫ x,(24/R)*(Real.exp x+Real.exp (-x)) ∂μ := integral_mono ht hu hp
    _ = (24/R)*(Real.exp (m+(v:ℝ)/2)+Real.exp (-m+(v:ℝ)/2)) := by
      rw [integral_const_mul,integral_add hE₁ hE₂]
      have he₁ := congrFun (mgf_fun_id_gaussianReal (μ:=m) (v:=v)) 1
      have he₂ := congrFun (mgf_fun_id_gaussianReal (μ:=m) (v:=v)) (-1)
      simp only [mgf,one_mul,mul_one,one_pow,neg_one_mul,mul_neg_one,neg_sq] at he₁ he₂
      rw [he₁,he₂]
    _ ≤ _ := by
      have h₁ : Real.exp (m+(v:ℝ)/2)≤Real.exp (χ+V/2) := by
        apply Real.exp_le_exp.mpr
        linarith [le_abs_self m]
      have h₂ : Real.exp (-m+(v:ℝ)/2)≤Real.exp (χ+V/2) := by
        apply Real.exp_le_exp.mpr
        linarith [neg_le_abs m]
      calc
        _ ≤ (24/R)*(Real.exp (χ+V/2)+Real.exp (χ+V/2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
        _ = _ := by ring

end SKFock

#print axioms SKFock.gaussian_absolute_cubic_tail
