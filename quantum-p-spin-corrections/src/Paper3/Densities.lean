module

public import Paper3.Ties
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
def changeLaw (μ : Measure Loop) (h : Loop → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (h x)
def entropy (μ : Measure Loop) (h : Loop → ℝ) :=
  ∫ x, h x * Real.log (h x) ∂μ
structure Density (μ : Measure Loop) (h : Loop → ℝ) : Prop where
  meas : Measurable h
  nn : ∀ x, 0 ≤ h x
  mass : (∫ x, h x ∂μ) = 1
  fin : Integrable (fun x => h x * Real.log (h x)) μ

section
omit [IsProbabilityMeasure μ]
theorem Density.int (a : Density μ h) : Integrable h μ :=
  Integrable.of_integral_ne_zero (a.mass.trans_ne one_ne_zero)

theorem Density.change (a : Density μ h) (f : Loop → ℝ) :
    (∫ x, f x ∂changeLaw μ h) = ∫ x, h x*f x ∂μ := by
  rw [changeLaw,integral_withDensity_eq_integral_toReal_smul a.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (a.nn _)]

theorem Density.mass_on (a : Density μ h) {A : Set Loop} (ha : MeasurableSet A) :
    changeLaw μ h A = ENNReal.ofReal (∫ x in A, h x ∂μ) := by
  rw [changeLaw,withDensity_apply _ ha,
    ofReal_integral_eq_lintegral_ofReal a.int.integrableOn (ae_of_all _ a.nn)]

theorem Density.prob (a : Density μ h) : IsProbabilityMeasure (changeLaw μ h) := by
  constructor
  rw [a.mass_on MeasurableSet.univ,setIntegral_univ,a.mass,ENNReal.ofReal_one]

theorem Density.log_int (a : Density μ h) : Integrable (fun x => Real.log (h x)) (changeLaw μ h) := by
  rw [changeLaw,integrable_withDensity_iff a.meas.ennreal_ofReal (ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (a.nn _),mul_comm] using a.fin

end
theorem Density.nonneg (a : Density μ h) : 0 ≤ entropy μ h := by
  have hh (x : Loop) : h x - 1 ≤ h x * Real.log (h x) := by
    rcases (a.nn x).eq_or_lt with e|e
    · rw [← e];norm_num
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr e)
    rw [Real.log_inv] at he
    have h₁ := mul_le_mul_of_nonneg_left he e.le
    rw [mul_sub,mul_inv_cancel₀ e.ne'] at h₁
    linarith
  have he := integral_mono (a.int.sub (integrable_const 1)) a.fin hh
  simpa [Pi.sub_def,integral_sub a.int (integrable_const 1),a.mass,entropy] using he

theorem unit_density (μ : Measure Loop) [IsProbabilityMeasure μ] : Density μ (fun _ => 1) :=
  ⟨measurable_const,fun _ => zero_le_one,by simp,by simp⟩

theorem Density.tensor (a : Density μ h) (n : ℕ) :
    law (changeLaw μ h) n = (law μ n).withDensity
      (fun w => ENNReal.ofReal (∏ i, h (w i))) := by
  have := a.prob
  have hi : Integrable (fun w : Paths n => ∏ i, h (w i)) (law μ n) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_fintype_prod_eq_prod (fun _ : Fin n => h)]
    simp [a.mass]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← ofReal_integral_eq_lintegral_ofReal
    hi.integrableOn (ae_of_all _ fun w => prod_nonneg (fun _ _ => a.nn _))]
  unfold law
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun _ : Fin n => h),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg a.nn)]
  exact prod_congr rfl fun i _ => (a.mass_on (hs i)).symm

theorem of_bounded (hb : B h) (hn : ∀ x, 0 ≤ h x) (hm : (∫ x, h x ∂μ) = 1) :
    Density μ h := by
  refine ⟨hb.meas,hn,hm,?_⟩
  obtain ⟨C,_,hc⟩ := hb.bd
  obtain ⟨b,hb'⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=C)).bddAbove_image
    Real.continuous_mul_log.abs.continuousOn
  exact B.int μ (B.of_bound (hb.meas.mul hb.meas.log) (c:=b) fun x =>
    hb' ⟨h x,⟨hn _,(le_abs_self _).trans (hc _)⟩,rfl⟩)
end Paper3.Lap
