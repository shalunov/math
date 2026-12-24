module
public import IUPrintedEntropyDualRepresentativeStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

omit [IsProbabilityMeasure π] in
theorem negLog_integrable_of_finite_entropy {a : X→ℝ} (hm : Measurable a)
    (hA : ∀ᵐ x ∂π, a x≤1) (hf : functionEntropy π a≠∞) :
    Integrable (fun x=> -Real.log (a x)) π := by
  have hp : ∀ᵐ x ∂π, 0<a x := by
    have h := ae_lt_top' (extendedLogLoss_measurable.comp_aemeasurable hm.aemeasurable) hf
    filter_upwards [h] with x hx
    by_contra! hn
    change extendedLogLoss (a x)<∞ at hx
    simp only [extendedLogLoss,ite_eq_right (not_lt_of_ge hn),lt_self_iff_false] at hx
  have h0 : ∀ᵐ x ∂π, 0≤-Real.log (a x) := by
    filter_upwards [hp,hA] with x h1 h2
    exact neg_nonneg.mpr (Real.log_nonpos h1.le h2)
  refine ⟨(Real.measurable_log.comp hm).neg.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal h0]
  refine lt_top_iff_ne_top.mpr (fun he=>hf ?_)
  exact (lintegral_congr_ae (hp.mono fun x hx=> by simp only [extendedLogLoss,ite_eq_left hx])).trans he

omit [IsProbabilityMeasure π] in
theorem functionEntropy_pos_ae {a : X→ℝ} (hm : Measurable a) (hf : functionEntropy π a≠∞) :
    ∀ᵐ x ∂π, 0<a x := by
  have h := ae_lt_top' (extendedLogLoss_measurable.comp_aemeasurable hm.aemeasurable) hf
  filter_upwards [h] with x hx
  by_contra! hn
  change extendedLogLoss (a x)<∞ at hx
  simp only [extendedLogLoss,ite_eq_right (not_lt_of_ge hn),lt_self_iff_false] at hx

theorem functionEntropy_le_of_ratio_budget {a b : X→ℝ} (hm : Measurable a) (hbm : Measurable b)
    (h0 : ∀ x, 0≤a x) (h1 : ∀ x,a x≤1) (hb : ∀ x, 0<b x ∧ b x≤1)
    (hR : ∫⁻ x, ENNReal.ofReal (a x/b x) ∂π≤1) :
    functionEntropy π b ≤ functionEntropy π a := by
  by_cases hf : functionEntropy π a = ∞
  · rw [hf]
    exact le_top
  have haP := functionEntropy_pos_ae π hm hf
  let ga (x : X) := -Real.log (a x)
  let gb (x : X) := -Real.log (b x)
  let R (x : X) := a x/b x
  have hRi : Integrable R π := by
    refine ⟨(hm.div hbm).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x=>div_nonneg (h0 x) (hb x).1.le))]
    exact hR.trans_lt ENNReal.one_lt_top
  have hAI : Integrable ga π := negLog_integrable_of_finite_entropy π hm (Eventually.of_forall h1) hf
  have hB0 (x : X) : 0≤gb x := neg_nonneg.mpr (Real.log_nonpos (hb x).1.le (hb x).2)
  have hSlope : ∀ᵐ x ∂π, gb x ≤ ga x+R x-1 := by
    filter_upwards [haP] with x hx
    have h := Real.log_le_sub_one_of_pos (div_pos hx (hb x).1)
    rw [Real.log_div hx.ne' (hb x).1.ne'] at h
    dsimp [ga,gb,R]
    linarith
  have hBI : Integrable gb π := (hAI.add hRi).mono' (Real.measurable_log.comp hbm).neg.aestronglyMeasurable
    (hSlope.mono fun x hx=>by
      change ‖gb x‖≤ga x+R x
      rw [Real.norm_eq_abs,abs_of_nonneg (hB0 x)]
      linarith)
  have hIR : ∫ x, R x ∂π ≤ 1 := by
    have h := hR
    rw [←ofReal_integral_eq_lintegral_ofReal hRi
      (Eventually.of_forall fun x=>div_nonneg (h0 x) (hb x).1.le),←ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h
  have hi := integral_mono_ae hBI ((hAI.add hRi).sub (integrable_const (1:ℝ))) hSlope
  have he : (∫ x, gb x ∂π)≤∫ x,ga x ∂π := by
    change (∫ x,gb x ∂π) ≤ ∫ x,(ga+R) x-(fun _=> (1:ℝ)) x ∂π at hi
    rw [integral_sub (hAI.add hRi) (integrable_const _)] at hi
    simp only [Pi.add_apply] at hi
    rw [integral_add hAI hRi,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hi
    linarith
  have E₁ : functionEntropy π b = ENNReal.ofReal (∫ x, gb x ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hBI (Eventually.of_forall hB0)]
    exact lintegral_congr (fun x=>by simp only [extendedLogLoss,ite_eq_left (hb x).1,gb])
  have E₂ : functionEntropy π a = ENNReal.ofReal (∫ x, ga x ∂π) := by
    have hA0 := haP.mono fun x hx=>neg_nonneg.mpr (Real.log_nonpos hx.le (h1 x))
    rw [ofReal_integral_eq_lintegral_ofReal hAI hA0]
    exact lintegral_congr_ae (haP.mono fun x hx=>by simp only [extendedLogLoss,ite_eq_left hx,ga])
  rw [E₁,E₂]
  exact ENNReal.ofReal_le_ofReal he

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.functionEntropy_le_of_ratio_budget
