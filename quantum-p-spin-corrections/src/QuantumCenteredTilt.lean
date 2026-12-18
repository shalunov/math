module

public import QuantumCenteredExpansion
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

open MeasureTheory InformationTheory Set
open scoped ENNReal
namespace FiniteOrderHelper.QuantumLocal

/-- The genuine exponential tilt has finite KL and attains the entropy
variational bound. Normalization is with respect to the exact reference law. -/
theorem physical_tilt_identity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (he : Integrable (fun w => Real.exp (g w)) μ)
    (hg : Integrable g (μ.tilted g)) :
    klDiv (μ.tilted g) μ ≠ ⊤ ∧
    (klDiv (μ.tilted g) μ).toReal =
      (∫ w, g w ∂(μ.tilted g))-Real.log (∫ w, Real.exp (g w) ∂μ) := by
  letI := isProbabilityMeasure_tilted he
  have ha := tilted_absolutelyContinuous μ g
  have hab : llr (μ.tilted g) μ =ᵐ[μ.tilted g]
      (fun x => g x - Real.log (∫ x, Real.exp (g x) ∂μ)) :=
    ha.ae_le (log_rnDeriv_tilted_left_self he)
  have hi : Integrable (llr (μ.tilted g) μ) (μ.tilted g) :=
    (hg.sub (integrable_const _)).congr hab.symm
  refine ⟨klDiv_ne_top ha hi,?_⟩
  rw [toReal_klDiv ha hi,probReal_univ,probReal_univ,add_sub_cancel_right,
    integral_congr_ae hab,integral_sub hg (integrable_const _),
    integral_const,probReal_univ,smul_eq_mul,one_mul]

/-- With centered score g, its actual tilt costs no more than the second
moment E[g²e^|g|]. For g=U_p/p this is the admissibility bound O(p⁻²). -/
theorem centered_tilt_entropy_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (he : Integrable (fun w => Real.exp (g w)) μ)
    (hg : Integrable g μ) (hm : Integrable (fun x => (g x)^2*Real.exp |g x|) μ)
    (hf : Measurable g) (hc : (∫ w, g w ∂μ)=0) :
    klDiv (μ.tilted g) μ ≠ ⊤ ∧
      (klDiv (μ.tilted g) μ).toReal ≤ ∫ x, (g x)^2*Real.exp |g x| ∂μ := by
  obtain ⟨hint,hh⟩ := centered_tilt_numerator hg hm hf hc
  have hTilt : Integrable g (μ.tilted g) :=
    (integrable_tilted_iff he _).2 (by simpa only [smul_eq_mul,mul_comm] using hint)
  obtain ⟨hfin,hF⟩ := physical_tilt_identity he hTilt
  let Z := ∫ w, Real.exp (g w) ∂μ
  have hZ' : 1≤ Z := by
    have h := integral_mono ((integrable_const (1:ℝ)).add hg) he
      (fun w => by simpa only [Pi.add_apply,add_comm] using Real.add_one_le_exp (g w))
    simpa only [Pi.add_apply,integral_add (integrable_const (1:ℝ)) hg,integral_const,
      probReal_univ,smul_eq_mul,one_mul,hc,add_zero,Z] using h
  have hZ0 : 0<Z := lt_of_lt_of_le one_pos hZ'
  have hn : (∫ w, g w ∂(μ.tilted g)) = (∫ w, g w*Real.exp (g w) ∂μ)/Z := by
    rw [integral_tilted]
    simp_rw [smul_eq_mul,div_mul_eq_mul_div,mul_comm (Real.exp _) (g _)]
    exact integral_div _ _
  rw [hn] at hF
  have hlog : 0≤Real.log Z := Real.log_nonneg hZ'
  have hnon : 0 ≤ ∫ x, (g x)^2*Real.exp |g x| ∂μ :=
    integral_nonneg fun _ => by positivity
  refine ⟨hfin,?_⟩
  change (klDiv (μ.tilted g) μ).toReal =
      (∫ w, g w*Real.exp (g w) ∂μ)/Z-Real.log Z at hF
  rw [hF]
  have hv := (le_abs_self (∫ w, g w*Real.exp (g w) ∂μ)).trans hh
  have hdiv : (∫ w, g w*Real.exp (g w) ∂μ)/Z ≤ ∫ x, (g x)^2*Real.exp |g x| ∂μ :=
    (div_le_iff₀ hZ0).2 (hv.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ' hnon))
  linarith only [hlog,hdiv]
end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.centered_tilt_entropy_bound
