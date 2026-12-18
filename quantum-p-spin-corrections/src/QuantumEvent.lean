module

public import QuantumLocal
public import Mathlib.InformationTheory.KullbackLeibler.Basic
@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace FiniteOrderHelper.QuantumLocal

/-- Scalar perspective bound for one measurable cell, obtained directly by
Jensen on the restricted measure with the actual RN derivative. -/
lemma cell_KL_lower {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (hInt : Integrable (llr ν μ) ν) {S : Set Ω} (hS : MeasurableSet S)
    (hpos : 0 < μ.real S) :
    μ.real S * klFun (ν.real S / μ.real S) ≤
       ∫ x in S, klFun (ν.rnDeriv μ x).toReal ∂μ := by
  have hm : (μ.restrict S).real univ = μ.real S  := measureReal_restrict_apply_univ S
  letI : NeZero (μ.restrict S) := ⟨fun h => by
    rw [h] at hm
    simp at hm
    exact hpos.ne' hm.symm⟩
  have hai := (integrable_klFun_rnDeriv_iff hAC).2 hInt
  have hh := ConvexOn.map_average_le (μ := μ.restrict S) convexOn_klFun
    continuous_klFun.continuousOn isClosed_Ici
    (f := fun x => (ν.rnDeriv μ x).toReal)
    (by simp) Measure.integrable_toReal_rnDeriv.integrableOn hai.integrableOn
  have hx : (∫ x in S, (ν.rnDeriv μ x).toReal ∂μ) = ν.real S := by
    simpa only [mul_one,integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
      using (setIntegral_toReal_rnDeriv_mul (f := fun _ => (1:ℝ)) hAC hS)
  rw [average_eq,average_eq,hm,hx,smul_eq_mul,smul_eq_mul,←div_eq_inv_mul] at hh
  have H := mul_le_mul_of_nonneg_left hh hpos.le
  rwa [←mul_assoc, mul_inv_cancel₀ hpos.ne',one_mul] at H

/-- Exact event data-processing inequality, including target mass 0 or 1.
The reference mass is strictly between 0 and 1, as for positive circle lag. -/
theorem event_binaryKL {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hAC : ν ≪ μ)
    (hInt : Integrable (llr ν μ) ν) {S : Set Ω} (hS : MeasurableSet S)
    (hpos : 0 < μ.real S) (hlt : μ.real S < 1) :
    binaryKL (ν.real S) (μ.real S) ≤ (klDiv ν μ).toReal := by
  have ha := cell_KL_lower hAC hInt hS hpos
  have hm := measureReal_compl (μ := μ) hS
  rw [probReal_univ] at hm
  have hn := measureReal_compl (μ := ν) hS
  rw [probReal_univ] at hn
  have hb := cell_KL_lower hAC hInt hS.compl
      (show 0 < μ.real Sᶜ by simpa [hm] using sub_pos.2 hlt)
  rw [hm,hn] at hb
  have hs := add_le_add ha hb
  rw [integral_add_compl hS ((integrable_klFun_rnDeriv_iff hAC).2 hInt),
      ←toReal_klDiv_eq_integral_klFun hAC] at hs
  exact hs

/-- For the measurable jump-parity event the entropy in the trial law can
directly control the pointwise correlation difference. -/
theorem event_deviation {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hAC : ν ≪ μ)
    (hInt : Integrable (llr ν μ) ν) {S : Set Ω} (hS : MeasurableSet S)
    (hpos : 0 < μ.real S) (hlt : μ.real S < 1) :
    |ν.real S-μ.real S| ≤ 2*Real.sqrt (μ.real S)*Real.sqrt ((klDiv ν μ).toReal) +
      (klDiv ν μ).toReal :=
  deviation_of_binaryKL measureReal_nonneg
    (le_trans (measureReal_mono (subset_univ S)) (by simp)) hpos hlt
    (event_binaryKL hAC hInt hS hpos hlt)

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.event_deviation
