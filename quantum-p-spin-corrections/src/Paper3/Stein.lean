module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Paper3.Split
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace Paper3.Conc

theorem pdf_integrable {f : ℝ → ℝ} (hi : Integrable f normal) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [normal,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
  simpa [smul_eq_mul,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using hi

theorem pdf_deriv (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1)
    (-(gaussianPDFReal 0 1 x*x)) x := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  have h := (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).const_mul
    (Real.sqrt (2*Real.pi))⁻¹
  convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply,Pi.pow_apply]; push_cast; ring)

theorem stein {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hi : Integrable f normal) (hd : Integrable d normal)
    (hx : Integrable (fun x => x*f x) normal) :
    (∫ x, x*f x ∂normal) = ∫ x, d x ∂normal := by
  have hu : Integrable ((fun x => -(gaussianPDFReal 0 1 x*x)) * f) := by
    simpa only [Pi.mul_def,Pi.neg_def,neg_mul,mul_assoc] using (pdf_integrable hx).neg
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=gaussianPDFReal 0 1) (v:=f) (u':=fun x => -(gaussianPDFReal 0 1 x*x)) (v':=d)
    (fun x _ => pdf_deriv x) (fun x _ => hf x) (pdf_integrable hd) hu (pdf_integrable hi)
  rw [normal,integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero (f:=d)]
  simpa only [neg_mul,mul_assoc,integral_neg,neg_neg,smul_eq_mul] using h.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem eval_abs_int (i : ι) : Integrable (fun g : ι → ℝ => |g i|) (product ι) := by
  have h : Integrable id normal := (memLp_id_gaussianReal 1).integrable (by simp)
  exact ((measurePreserving_eval (fun _ : ι => normal) i).integrable_comp
    h.aestronglyMeasurable |>.mpr h).abs

omit [DecidableEq ι] in
theorem bounded_int {f : (ι → ℝ) → ℝ} (hm : Measurable f) {C : ℝ} (h : ∀ g, |f g| ≤ C) :
    Integrable f (product ι) :=
  Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun g => by
    rw [Real.norm_eq_abs]; exact h g)

omit [DecidableEq ι] in
theorem coord_weight (i : ι) {f : (ι → ℝ) → ℝ} (hm : Measurable f)
    {C : ℝ} (h : ∀ g, |f g| ≤ C) :
    Integrable (fun g => g i*f g) (product ι) := by
  apply ((eval_abs_int i).mul_const C).mono' (((measurable_pi_apply i).mul hm).aestronglyMeasurable)
  apply ae_of_all
  intro g
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem stein_product (i : ι) {f d : (ι → ℝ) → ℝ} (hm : Measurable f) (hd : Measurable d)
    {C D : ℝ} (hb : ∀ g, |f g| ≤ C) (he : ∀ g, |d g| ≤ D)
    (hh : ∀ g x, HasDerivAt (fun v => f (Function.update g i v)) (d (Function.update g i x)) x) :
    (∫ g, g i*f g ∂product ι) = ∫ g, d g ∂product ι := by
  rw [← (avg_int (f:=fun g => g i * f g) ((measurable_pi_apply i).mul hm) (coord_weight i hm hb) i).2,
    ← (avg_int hd (bounded_int hd he) i).2]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  simp only [avg,Function.update_self]
  have hi : Integrable id normal := (memLp_id_gaussianReal 1).integrable (by simp)
  apply stein (d:=fun v => d (Function.update g i v)) (hh g)
  · exact Integrable.of_bound (coord_meas hm i g).aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)
  · exact Integrable.of_bound (coord_meas hd i g).aestronglyMeasurable D
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact he _)
  · apply (hi.abs.mul_const C).mono' (f:=fun x => x * f (Function.update g i x)) (measurable_id.mul (coord_meas hm i g)).aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
end Paper3.Conc
