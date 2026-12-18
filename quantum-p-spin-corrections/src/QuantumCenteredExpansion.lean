module

public import QuantumCumulantScalars
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory
namespace FiniteOrderHelper.QuantumLocal

/-- Probability-level Taylor estimate; the score need not be bounded.
Centering removes the first order and retains the actual second moment. -/
theorem centered_exp_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) (hg₂ : Integrable (fun w => (g w)^2) μ)
    (he : Integrable (fun w => Real.exp (g w)) μ)
    (h₃ : Integrable (fun w => |g w|^3 * Real.exp |g w|) μ)
    (hcenter : (∫ w, g w ∂μ) = 0) :
    1 ≤ (∫ w, Real.exp (g w) ∂μ) ∧
    |(∫ w, Real.exp (g w) ∂μ)-1-(∫ w, (g w)^2 ∂μ)/2| ≤
      ∫ w, |g w|^3 * Real.exp |g w| ∂μ := by
  constructor
  · have h := integral_mono ((integrable_const (1:ℝ)).add hg) he
      (fun w => by simpa only [Pi.add_apply, add_comm] using Real.add_one_le_exp (g w))
    simpa only [Pi.add_apply,integral_add (integrable_const (1:ℝ)) hg,integral_const,
      probReal_univ,smul_eq_mul,one_mul,hcenter,add_zero] using h
  · have hRw :
        (∫ w, Real.exp (g w)-1-g w-(g w)^2/2 ∂μ) =
            (∫ w, Real.exp (g w) ∂μ)-1-(∫ w, (g w)^2 ∂μ)/2 := by
      have hi : Integrable (fun w => Real.exp (g w)-1-g w) μ := (he.sub (integrable_const _)).sub hg
      have hj : Integrable (fun w => Real.exp (g w)-1) μ := he.sub (integrable_const _)
      rw [integral_sub hi (hg₂.div_const 2),
          integral_sub hj hg,integral_sub he (integrable_const (1:ℝ)),
          integral_div,integral_const,probReal_univ,smul_eq_mul,one_mul,hcenter,sub_zero]
    rw [← hRw]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (((he.sub (integrable_const _)).sub hg).sub (hg₂.div_const _)).abs
        h₃ (fun w => exp_second_any (g w)))

/-- Integrated first exponential difference against a centered score.
This bounds the numerator in entropy of its exponential tilt. -/
theorem centered_tilt_numerator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) (hm : Integrable (fun w => (g w)^2 * Real.exp |g w|) μ)
    (hf : Measurable g) (hc : (∫ w, g w ∂μ)=0) :
    Integrable (fun w => g w*Real.exp (g w)) μ ∧
    |∫ w, g w*Real.exp (g w) ∂μ| ≤ ∫ w, (g w)^2 * Real.exp |g w| ∂μ := by
  have hb (w : Ω) :
      |g w*(Real.exp (g w)-1)| ≤ (g w)^2 * Real.exp |g w| := by
    rw [abs_mul]
    calc
      _ ≤ |g w| *(|g w| * Real.exp |g w|) :=
        mul_le_mul_of_nonneg_left (exp_first_any (g w)) (abs_nonneg _)
      _ = _ := by rw [← mul_assoc, ← sq, sq_abs]
  have hI : Integrable (fun w => g w*(Real.exp (g w)-1)) μ :=
    hm.mono' (hf.mul ((Real.continuous_exp.measurable.comp hf).sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs] using hb w))
  have hJ : Integrable (fun w => g w*Real.exp (g w)) μ :=
    (hI.add hg).congr (ae_of_all _ (fun w => by dsimp; ring))
  refine ⟨hJ,?_⟩
  have hZ : (∫ w, g w*(Real.exp (g w)-1) ∂μ) = ∫ w, g w*Real.exp (g w) ∂μ := by
    simp_rw [mul_sub,mul_one]
    rw [integral_sub hJ hg,hc,sub_zero]
  rw [←hZ]
  exact abs_integral_le_integral_abs.trans ((integral_mono hI.abs hm) hb)
end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.centered_exp_second
#print axioms FiniteOrderHelper.QuantumLocal.centered_tilt_numerator
