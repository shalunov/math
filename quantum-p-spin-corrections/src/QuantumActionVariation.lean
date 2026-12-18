module

public import QuantumActualAction

@[expose] public section

open MeasureTheory Set Filter
open scoped Interval
namespace FiniteOrderHelper.QuantumScore
open FreeQuantum JumpVariance
open Paper3.FreePair.Circle

noncomputable def avgMismatch (β : ℝ) (ν : Measure Paper3.Loop) (r : ℝ) :=
  ∫ t in Icc 0 β, ∫ w, QuantumLocal.mismatch β r (w,t) ∂ν

lemma abs_F_bound {β : ℝ} (hβ : 0≤β) (r : ℝ) (w : Paper3.Loop) : |F β r w| ≤ β := by
  rw [abs_of_nonneg (F_nonneg _ _ _), ←QuantumLocal.actual_arc_integral]
  have hi : (∫ t in Icc 0 β, QuantumLocal.mismatch β r (w,t)) ≤ (∫ t in Icc 0 β, (1:ℝ)) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => ?_) (integrable_const _) (ae_of_all _ fun t => ?_) <;>
      (dsimp [QuantumLocal.mismatch]; split <;> norm_num)
  simpa [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hβ] using hi

lemma avgMismatch_eq_F (β r : ℝ) (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    avgMismatch β ν r = ∫ w, F β r w ∂ν := by
  let τ : Measure ℝ := volume.restrict (Icc 0 β)
  have hI : Integrable (QuantumLocal.mismatch β r) (ν.prod τ) := by
    refine (integrable_const (1:ℝ)).mono' (QuantumLocal.mismatch_meas β r).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    unfold QuantumLocal.mismatch
    split <;> norm_num
  change (∫ t, ∫ w, QuantumLocal.mismatch β r (w,t) ∂ν ∂τ) = _
  rw [←integral_integral_swap (f:=fun w t => QuantumLocal.mismatch β r (w,t)) hI]
  exact integral_congr_ae (ae_of_all _ fun w => QuantumLocal.actual_arc_integral β r w)

lemma score_fubini_kernel {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ)
    (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    Integrable (fun z : Paper3.Loop × ℝ => c β Γ z.2^(p-1)*F β z.2 z.1)
      (ν.prod (volume.restrict (Icc 0 (β/2)))) := by
  have hm : Continuous (c β Γ) := continuous_iff_continuousAt.mpr
    (fun r => (deriv_c β Γ r).continuousAt)
  have hg : Measurable (fun z : Paper3.Loop × ℝ => c β Γ z.2^(p-1)*F β z.2 z.1) :=
    ((hm.measurable.comp measurable_snd).pow_const _).mul (F_joint_meas β)
  refine (integrable_const β).mono' hg.aestronglyMeasurable ?_
  have hb : MeasurableSet {z : Paper3.Loop × ℝ | ‖c β Γ z.2^(p-1)*F β z.2 z.1‖ ≤ β} :=
    measurableSet_le hg.norm measurable_const
  apply (Measure.ae_prod_iff_ae_ae hb).2
  refine ae_of_all _ fun w => (ae_restrict_mem measurableSet_Icc).mono (fun r hr => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (c_pos β Γ r).le]
  have hC : c β Γ r ≤ 1 := by
    refine (c_exp_upper hβ hΓ hr).trans (Real.exp_le_one_iff.2 ?_)
    have hk := kzero_pos hβ hΓ
    exact neg_nonpos.2 (mul_nonneg (mul_nonneg (by norm_num) hk.le) hr.1)
  exact (mul_le_mul (pow_le_one₀ (c_pos β Γ r).le hC) (abs_F_bound hβ.le r w)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem score_expectation {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ)
    (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    (∫ w, score β Γ p w ∂ν) =
      -(p:ℝ) * (∫ r in Icc 0 (β/2), c β Γ r^(p-1)*avgMismatch β ν r) := by
  have hI := score_fubini_kernel hβ hΓ p ν
  unfold score
  simp_rw [intervalIntegral.integral_of_le (show 0≤β/2 by positivity),
     ←integral_Icc_eq_integral_Ioc,integral_const_mul]
  rw [integral_integral_swap (f:=fun w r => c β Γ r^(p-1)*F β r w) hI]
  simp_rw [integral_const_mul,avgMismatch_eq_F]

lemma avgMismatch_weighted_integrable {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ)
    (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    IntegrableOn (fun r => c β Γ r^(p-1)*avgMismatch β ν r) (Icc 0 (β/2)) := by
  have h := (score_fubini_kernel hβ hΓ p ν).integral_prod_right
  simp_rw [integral_const_mul,avgMismatch_eq_F] at h ⊢
  exact h

/-- Exact first variation of the original folded quadratic covariance
functional, with no approximations and no extra stationarity assumption.
This is the linear term in FiniteOrder §5 lines 431–433. -/
theorem actual_first_variation {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] :
    (p:ℝ)/2*(∫ r in Icc 0 (β/2), c β Γ r^(p-1)*
      (∫ t in Icc 0 β, QuantumLocal.qcorr β r ν t-c β Γ r)) =
      (∫ w, score β Γ p w ∂ν)-(∫ w, score β Γ p w ∂(μ β Γ)) := by
  letI := free_prob hβ.le hΓ.le
  have hEq (r : ℝ) (hr : r ∈ Icc 0 (β/2)) :
      (∫ t in Icc 0 β, QuantumLocal.qcorr β r ν t-c β Γ r) =
        -2*(avgMismatch β ν r-avgMismatch β (μ β Γ) r) := by
    have hr' : r∈Icc 0 β := ⟨hr.1,hr.2.trans (by linarith)⟩
    have hpre (t : ℝ) (ht : t∈Icc 0 β) :
        QuantumLocal.qcorr β r ν t-c β Γ r =
          -2*( (∫ w, QuantumLocal.mismatch β r (w,t) ∂ν) -
                ∫ w, QuantumLocal.mismatch β r (w,t) ∂(μ β Γ)) := by
      rw [←actual_free_corr_shift hΓ.le hr' ht]
      simp only [QuantumLocal.qcorr]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hpre,integral_const_mul]
    have hInt (ρ : Measure Paper3.Loop) [IsProbabilityMeasure ρ] :
        IntegrableOn (fun t => ∫ w, QuantumLocal.mismatch β r (w,t) ∂ρ) (Icc 0 β) := by
      let τ : Measure ℝ := volume.restrict (Icc 0 β)
      have hI : Integrable (QuantumLocal.mismatch β r) (ρ.prod τ) :=
        (integrable_const (1:ℝ)).mono' (QuantumLocal.mismatch_meas β r).aestronglyMeasurable
        (ae_of_all _ fun z => by unfold QuantumLocal.mismatch; split <;> norm_num)
      exact hI.integral_prod_right
    rw [integral_sub (hInt ν) (hInt (μ β Γ))]
    rfl
  have hOut (r : ℝ) (hr : r ∈ Icc 0 (β/2)) :
    c β Γ r^(p-1)*(∫ t in Icc 0 β, QuantumLocal.qcorr β r ν t-c β Γ r) =
      -2*(c β Γ r^(p-1)*avgMismatch β ν r-c β Γ r^(p-1)*avgMismatch β (μ β Γ) r) := by
    rw [hEq r hr]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hOut,integral_const_mul,
      integral_sub (avgMismatch_weighted_integrable hβ hΓ p ν)
        (avgMismatch_weighted_integrable hβ hΓ p (μ β Γ)),
      score_expectation hβ hΓ p ν,score_expectation hβ hΓ p (μ β Γ)]
  ring

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.actual_first_variation
