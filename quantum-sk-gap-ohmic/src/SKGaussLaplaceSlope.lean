module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import SKConditionalBranch

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace SK.ScalarCascade

theorem exp_abs_integrable (a : ℝ) (_ha : 0 ≤ a) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun y : ℝ => Real.exp (a * |y|)) (gaussianReal μ v) := by
  refine ((integrable_exp_mul_gaussianReal (μ:=μ) (v:=v) a).add
    (integrable_exp_mul_gaussianReal (μ:=μ) (v:=v) (-a))).mono'
    (by fun_prop) (Eventually.of_forall fun y => ?_)
  change ‖Real.exp (a * |y|)‖ ≤ Real.exp (a * y)+Real.exp ((-a) * y)
  rw [Real.norm_eq_abs,Real.abs_exp]
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hy,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem exp_abs_const_integrable (c a : ℝ) (ha : 0 ≤ a) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun y : ℝ => Real.exp (c+a * |y|)) (gaussianReal μ v) := by
  simp_rw [Real.exp_add]
  exact (exp_abs_integrable a ha μ v).const_mul _

def lap (v : ℝ≥0) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ y, Real.exp (t * y) * f y ∂gaussianReal 0 v

theorem lap_int {v : ℝ≥0} {f : ℝ→ℝ} (hf : Measurable f) (c a : ℝ)
    (ha : 0 ≤ a) (hcap : ∀ y, |f y| ≤ Real.exp (c+a * |y|)) (t : ℝ) :
    Integrable (fun y=>Real.exp (t * y) * f y) (gaussianReal 0 v) := by
  refine (exp_abs_const_integrable c (a+|t|) (by positivity) 0 v).mono'
    (((measurable_const.mul measurable_id).exp.mul hf).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,Real.abs_exp]
  apply (mul_le_mul_of_nonneg_left (hcap y) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have h := (le_abs_self (t * y)).trans_eq (abs_mul t y)
  linarith only [h, show (a+|t|) * |y|=a * |y|+|t| * |y| by ring]

/-- Location score with Gaussian reference, proved under no fixed-point or
    cascade hypothesis. A local scalar parameter derivative is controlled
    by the exact two-sided Gaussian exponential moments. -/
theorem lap_deriv {v : ℝ≥0} {f : ℝ→ℝ} (hf : Measurable f) (c a : ℝ)
    (ha : 0 ≤ a) (hcap : ∀ y, |f y| ≤ Real.exp (c+a * |y|)) (t : ℝ) :
    Integrable (fun y=>Real.exp (t * y) * (y * f y)) (gaussianReal 0 v) ∧
    HasDerivAt (lap v f) (lap v (fun y=>y * f y) t) t := by
  let μ := gaussianReal 0 v
  let S := Metric.ball t 1
  let F := fun (u y : ℝ)=>Real.exp (u * y) * f y
  let G := fun (u y : ℝ)=>Real.exp (u * y) * (y * f y)
  let C := a+(|t|+1)+1
  have hx (u : ℝ) : Measurable (F u) := (measurable_const.mul measurable_id).exp.mul hf
  have hy (u : ℝ) : Measurable (G u) :=
    (measurable_const.mul measurable_id).exp.mul (measurable_id.mul hf)
  have hn : S∈𝓝 t := Metric.ball_mem_nhds _ one_pos
  have hb : Integrable (fun y : ℝ=>Real.exp (c+C * |y|)) μ :=
    exp_abs_const_integrable c C (by unfold C; positivity) 0 v
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) hn (Eventually.of_forall fun u=>(hx u).aestronglyMeasurable)
    (lap_int hf c a ha hcap t) (hy t).aestronglyMeasurable
    (Eventually.of_forall fun y u hu=>?_ ) hb
    (Eventually.of_forall fun y u _=>?_ )
  · have htu : |u-t|<1 := by simpa [S,Real.dist_eq] using hu
    have hlu : |u| ≤ |t|+1 := by
      have h := abs_add_le (u-t) t
      rw [sub_add_cancel] at h
      linarith
    have huu : u * y ≤ (|t|+1) * |y| :=
      ((le_abs_self _).trans_eq (abs_mul u y)).trans
        (mul_le_mul_of_nonneg_right hlu (abs_nonneg _))
    change ‖Real.exp (u * y) * (y * f y)‖ ≤ Real.exp (c+C * |y|)
    rw [Real.norm_eq_abs,abs_mul,Real.abs_exp,abs_mul]
    calc
      Real.exp (u * y) * (|y| * |f y|) ≤
          Real.exp ((|t|+1) * |y|) * (Real.exp |y| * Real.exp (c+a * |y|)) :=
        mul_le_mul (Real.exp_le_exp.mpr huu)
          (mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (hcap y)
            (abs_nonneg _) (Real.exp_pos _).le)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
      _ = _ := by simp_rw [← Real.exp_add]; congr 1; unfold C; ring
  · have h0 : HasDerivAt (fun x : ℝ=>x * y) y u := by simpa using (hasDerivAt_id u).mul_const y
    have h1 := h0.exp.mul_const (f y)
    change HasDerivAt (fun x : ℝ=>Real.exp (x * y) * f y)
      (Real.exp (u * y) * (y * f y)) u
    simpa only [mul_assoc] using h1

/-- Exact physical change of Gaussian mean: the scalar multiplying the
    centered reference cancels from all normalized tilted expectations. -/
theorem gaussianPDF_location {v : ℝ≥0} (hv : v ≠ 0) (x y : ℝ) :
    gaussianPDFReal x v y = Real.exp (-(x^2/(2 * (v:ℝ)))) *
      gaussianPDFReal 0 v y * Real.exp ((x/(v:ℝ)) * y) := by
  have hp : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  unfold gaussianPDFReal
  simp only [sub_zero]
  rw [mul_left_comm, mul_assoc _ _ (Real.exp _), ← Real.exp_add,
    ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem gaussian_location_integral {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) (f : ℝ→ℝ) :
    (∫ y, f y ∂gaussianReal x v) =
      Real.exp (-(x^2/(2 * (v:ℝ)))) * lap v f (x/(v:ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul hv,lap,
    integral_gaussianReal_eq_integral_smul hv,← integral_const_mul]
  congr 1
  funext y
  simp only [smul_eq_mul,gaussianPDF_location hv x y]
  ring

end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.lap_deriv
#print axioms SK.ScalarCascade.gaussian_location_integral
