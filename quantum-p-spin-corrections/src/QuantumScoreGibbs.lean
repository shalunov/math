module

public import QuantumPass5Adapter
public import QuantumGibbs

@[expose] public section

open MeasureTheory Filter InformationTheory Set
open scoped ENNReal Topology Interval
namespace FiniteOrderHelper.QuantumScore
open JumpVariance FreeQuantum Paper3.FreePair.Circle

theorem score_uniform_bound {β Γ : ℝ} (hβ : 0 < β) (hΓ : 0 < Γ)
    (p : ℕ) (w : Paper3.Loop) : |score β Γ p w| ≤ (p:ℝ)* (β^2/2) := by
  have hF (r : ℝ) : F β r w ≤ β := by
    rw [←QuantumLocal.actual_arc_integral]
    have h := integral_mono_of_nonneg (μ:=volume.restrict (Icc 0 β))
      (ae_of_all _ (fun t => show 0 ≤ QuantumLocal.mismatch β r (w,t) from by
        unfold QuantumLocal.mismatch; split <;> norm_num)) (integrable_const (1:ℝ))
      (ae_of_all _ (fun t => show QuantumLocal.mismatch β r (w,t) ≤ 1 from by
        unfold QuantumLocal.mismatch; split <;> norm_num))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hβ.le,sub_zero,mul_one] at h
    exact h
  have hI : (∫ r in Ioc 0 (β/2), (c β Γ r)^(p-1)*F β r w) ≤ ∫ r in Ioc 0 (β/2), β := by
    apply integral_mono_of_nonneg (ae_of_all _ fun r =>
      mul_nonneg (pow_nonneg (c_pos β Γ r).le _) (F_nonneg β r w)) (integrable_const _)
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro r hr
    have hr' := Ioc_subset_Icc_self hr
    have hc : c β Γ r ≤ 1 := (c_exp_upper hβ hΓ hr').trans (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg (mul_nonneg (by norm_num) (kzero_pos hβ hΓ).le) hr'.1)))
    have hcp : (c β Γ r)^(p-1)≤1 := by simpa using pow_le_pow_left₀ (c_pos β Γ r).le hc (p-1)
    exact (mul_le_mul_of_nonneg_right hcp (F_nonneg β r w)).trans (by simpa using hF r)
  have hIn : 0≤∫ r in Ioc 0 (β/2), (c β Γ r)^(p-1)*F β r w :=
    integral_nonneg fun r => mul_nonneg (pow_nonneg (c_pos β Γ r).le _) (F_nonneg β r w)
  unfold score
  rw [intervalIntegral.integral_of_le (by positivity),abs_mul,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg hIn]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by positivity : 0 ≤ β/2),sub_zero] at hI
  exact mul_le_mul_of_nonneg_left (hI.trans_eq (by ring)) (Nat.cast_nonneg _)

theorem score_integrable_any {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ)
    (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] : Integrable (score β Γ p) ν :=
  (integrable_const ((p:ℝ)*(β^2/2))).mono'
    (score_meas β Γ p).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact score_uniform_bound hβ hΓ p w)

theorem exp_score_integrable_any {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ)
    (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    Integrable (fun w => Real.exp (score β Γ p w)) ν :=
  (integrable_const (Real.exp ((p:ℝ)*(β^2/2)))).mono'
    (Real.continuous_exp.measurable.comp (score_meas β Γ p)).aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (le_abs_self _ |>.trans (score_uniform_bound hβ hΓ p w)))

theorem tilt_sub_const {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (g : Ω → ℝ) (c : ℝ) : m.tilted (fun w => g w-c) = m.tilted g := by
  have hi : (∫ w, Real.exp (g w-c) ∂m) =
      Real.exp (-c) * (∫ w, Real.exp (g w) ∂m) := by
    simp_rw [sub_eq_neg_add,Real.exp_add,integral_const_mul]
  rw [Measure.tilted,Measure.tilted,hi]
  simp_rw [sub_eq_neg_add,Real.exp_add,mul_div_mul_left _ _ (Real.exp_ne_zero _)]

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.score_uniform_bound
#print axioms FiniteOrderHelper.QuantumScore.tilt_sub_const
