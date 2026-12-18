module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace FiniteOrderHelper.QuantumLocal

lemma klFun_dual_pointwise {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    x*t-(Real.exp t-1) ≤ klFun x := by
  rcases eq_or_lt_of_le hx with rfl|hx'
  · simp [klFun]
    positivity
  have h := mul_nonneg (Real.exp_pos t).le
    (klFun_nonneg (show 0 ≤ x/Real.exp t from div_nonneg hx (Real.exp_pos t).le))
  unfold klFun at h ⊢
  rw [Real.log_div hx'.ne' (Real.exp_ne_zero t),Real.log_exp] at h
  rw [mul_sub, mul_add, mul_one, ←mul_assoc, mul_comm (Real.exp t) (x/Real.exp t),
    div_mul_cancel₀ _ (Real.exp_ne_zero t)] at h
  linarith

/-- Exponential entropy upper bound for the actual relative entropy.
The score is integrable under the trial law and its exponential under
the reference law. The centering uses the exact, not estimated, normalization. -/
theorem gibbs_upper {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hAC : ν ≪ μ) (hInt : Integrable (llr ν μ) ν)
    (hg : Integrable g ν) (he : Integrable (fun x => Real.exp (g x)) μ)
    (hpos : 0 < ∫ x, Real.exp (g x) ∂μ) :
    (∫ x, g x ∂ν)-(klDiv ν μ).toReal ≤ Real.log (∫ x, Real.exp (g x) ∂μ) := by
  let m := ∫ x, Real.exp (g x) ∂μ
  let t := fun x => g x - Real.log m
  have ht : Integrable t ν := hg.sub (integrable_const _)
  have heq : (fun x => Real.exp (t x)) = fun x => Real.exp (g x)/m := by
    funext x
    rw [show t x = g x - Real.log m by rfl,Real.exp_sub,Real.exp_log hpos]
  have het : Integrable (fun x => Real.exp (t x)) μ := by rw [heq]; exact he.div_const _
  have hint₁ : Integrable (fun x => (ν.rnDeriv μ x).toReal * t x) μ :=
    (integrable_toReal_rnDeriv_mul_iff hAC).2 ht
  have hint₂ := (integrable_klFun_rnDeriv_iff hAC).2 hInt
  have h := integral_mono (hint₁.sub (het.sub (integrable_const _))) hint₂
    (fun x => klFun_dual_pointwise ENNReal.toReal_nonneg (t x))
  have hid : (∫ x, (ν.rnDeriv μ x).toReal * t x-(Real.exp (t x)-1) ∂μ) =
      (∫ x, (ν.rnDeriv μ x).toReal * t x ∂μ) -
        (∫ x, Real.exp (t x) ∂μ) + (∫ _ : Ω, 1 ∂μ) := by
    rw [show (∫ x, (ν.rnDeriv μ x).toReal * t x-(Real.exp (t x)-1) ∂μ) =
      (∫ x, (ν.rnDeriv μ x).toReal * t x ∂μ) - (∫ x, Real.exp (t x)-1 ∂μ) from
        integral_sub hint₁ (het.sub (integrable_const _)),
      show (∫ x, Real.exp (t x)-1 ∂μ) = (∫ x, Real.exp (t x) ∂μ)-(∫ _ : Ω, 1 ∂μ)
        from integral_sub het (integrable_const _)]
    ring
  change (∫ x, (ν.rnDeriv μ x).toReal * t x-(Real.exp (t x)-1) ∂μ) ≤ _ at h
  rw [hid, integral_toReal_rnDeriv_mul hAC,
      heq, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul,
      ←toReal_klDiv_eq_integral_klFun hAC] at h
  change ((∫ x, t x ∂ν) - m/m + 1) ≤ (klDiv ν μ).toReal at h
  rw [div_self hpos.ne'] at h
  dsimp [t] at h
  rw [integral_sub hg (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  linarith only [h]

/-- The actual exponential tilt attains the linear variational bound.
The conclusion records that its entropy is finite, not merely a convention
for toReal at infinity. -/
theorem gibbs_tilt_attains {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (he : Integrable (fun x => Real.exp (g x)) μ)
    (hg : Integrable g (μ.tilted g)) :
    klDiv (μ.tilted g) μ ≠ ⊤ ∧
    (∫ x, g x ∂(μ.tilted g))-(klDiv (μ.tilted g) μ).toReal =
       Real.log (∫ x, Real.exp (g x) ∂μ) := by
  haveI := isProbabilityMeasure_tilted he
  have ha := tilted_absolutelyContinuous μ g
  have hab := ha.ae_le (log_rnDeriv_tilted_left_self he)
  have hab' : llr (μ.tilted g) μ =ᵐ[μ.tilted g]
      (fun x => g x - Real.log (∫ x, Real.exp (g x) ∂μ)) := hab
  have hi : Integrable (llr (μ.tilted g) μ) (μ.tilted g) :=
    (hg.sub (integrable_const _)).congr hab'.symm
  refine ⟨klDiv_ne_top ha hi, ?_⟩
  rw [toReal_klDiv ha hi, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hab', integral_sub hg (integrable_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.gibbs_upper
#print axioms FiniteOrderHelper.QuantumLocal.gibbs_tilt_attains
