module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace FiniteOrderHelper.QuantumLocal

private lemma klFun_dual {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    x*t-(Real.exp t-1) ≤ klFun x := by
  rcases eq_or_lt_of_le hx with rfl|hx'
  · simp only [zero_mul,zero_sub,klFun_zero,neg_sub]
    linarith [Real.exp_pos t]
  have h := mul_nonneg (Real.exp_pos t).le
    (klFun_nonneg (show 0 ≤ x/Real.exp t from div_nonneg hx (Real.exp_pos t).le))
  unfold klFun at h ⊢
  rw [Real.log_div hx'.ne' (Real.exp_ne_zero t),Real.log_exp] at h
  have ht : Real.exp t*(x/Real.exp t*(Real.log x-t)+1-x/Real.exp t) =
      x*(Real.log x-t)+Real.exp t-x := by
    field_simp [Real.exp_ne_zero]
    <;> ring
  rw [ht] at h
  nlinarith only [h]

private lemma exp_remainder_global (t : ℝ) : Real.exp t-1-t ≤ 2*t^2*Real.exp |t| := by
  have he : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg _)
  have hn : 0 ≤ t^2 := sq_nonneg _
  by_cases ht : |t| ≤ 1
  · calc
      _ ≤ t^2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left he hn,hn]
  · have ha : 1 ≤ |t| := le_of_lt (lt_of_not_ge ht)
    have hsq : 1 ≤ t^2 := by
      rw [← sq_abs]
      exact one_le_pow₀ ha
    have hle : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.2 (le_abs_self _)
    have hab : -t ≤ Real.exp |t| :=
      (neg_le_abs t).trans (by linarith [Real.add_one_le_exp |t|])
    have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_pos |t|).le
    nlinarith only [hle,hab,hm]

/-- Weighted entropy/Fenchel bound at any η≤1. Taking η=√D gives equation
(7)'s weighted total variation estimate without a supremum over bounded scores. -/
lemma pointwise_weighted_tv {x j η : ℝ} (hx : 0 ≤ x) (hj : 0 ≤ j)
    (hl : 0 ≤ η) (hl' : η ≤ 1) :
    η*(j*|x-1|) ≤ klFun x+2*η^2*(j^2*Real.exp j) := by
  have ha : 0 ≤ η*j := mul_nonneg hl hj
  have he : Real.exp (η*j) ≤ Real.exp j := Real.exp_le_exp.2
    (by simpa using mul_le_mul_of_nonneg_right hl' hj)
  have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(η*j)^2 by positivity)
  rcases le_total 1 x with H|H
  · have h := klFun_dual hx (η*j)
    have h' := exp_remainder_global (η*j)
    rw [abs_of_nonneg ha] at h'
    rw [abs_of_nonneg (sub_nonneg.2 H)]
    nlinarith only [h,h',hp]
  · have h := klFun_dual hx (-(η*j))
    have h' := exp_remainder_global (-(η*j))
    rw [abs_neg,abs_of_nonneg ha,neg_sq] at h'
    rw [abs_of_nonpos (sub_nonpos.2 H)]
    nlinarith only [h,h',hp]

theorem weighted_tv_bound {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hAC : ν ≪ μ)
    (hInt : Integrable (llr ν μ) ν) {J : Ω → ℝ}
    (hJ : Measurable J) (hJn : ∀ ω, 0 ≤ J ω)
    (hMom : Integrable (fun ω => (J ω)^2*Real.exp (J ω)) μ)
    {η : ℝ} (hl : 0 < η) (hl' : η ≤ 1) :
    Integrable (fun ω => J ω*|(ν.rnDeriv μ ω).toReal-1|) μ ∧
    η*(∫ ω, J ω*|(ν.rnDeriv μ ω).toReal-1| ∂μ) ≤
      (klDiv ν μ).toReal+2*η^2*(∫ ω, (J ω)^2*Real.exp (J ω) ∂μ) := by
  have hk := (integrable_klFun_rnDeriv_iff hAC).2 hInt
  have hg := hMom.const_mul (2*η^2)
  have hf : Measurable (fun ω => J ω*|(ν.rnDeriv μ ω).toReal-1|) :=
    hJ.mul (continuous_abs.measurable.comp ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub measurable_const))
  have hp (ω : Ω) := pointwise_weighted_tv
    (x := (ν.rnDeriv μ ω).toReal) ENNReal.toReal_nonneg (hJn ω) hl.le hl'
  have hraw : Integrable (fun ω => η*(J ω*|(ν.rnDeriv μ ω).toReal-1|)) μ :=
    (hk.add hg).mono' (hf.const_mul η).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hl.le (mul_nonneg (hJn ω) (abs_nonneg _)))]
        exact hp ω)
  have h := integral_mono hraw (hk.add hg) hp
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hk hg,integral_const_mul,
    ←toReal_klDiv_eq_integral_klFun hAC] at h
  have hfi := hraw.const_mul η⁻¹
  simp only [←mul_assoc, inv_mul_cancel₀ hl.ne',one_mul] at hfi
  exact ⟨hfi,h⟩

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.weighted_tv_bound
