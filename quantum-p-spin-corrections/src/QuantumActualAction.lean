module

public import QuantumCircleFold
public import QuantumScoreL2

@[expose] public section

open MeasureTheory Set Filter
open scoped Interval
namespace FiniteOrderHelper.QuantumScore
open FreeQuantum JumpVariance
open Paper3.FreePair.Circle

noncomputable def lawCorr (ν : Measure Paper3.Loop) (z : ℝ×ℝ) :=
  ∫ w, Paper3.FreePair.pair w z ∂ν

noncomputable def lawAction (β : ℝ) (p : ℕ) (ν : Measure Paper3.Loop) :=
   (1:ℝ)/4 * (∫ z, (lawCorr ν z)^p ∂Paper3.Thermo.area β)

lemma lawCorr_meas (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] : Measurable (lawCorr ν) :=
  Paper3.FreePair.pair_meas.stronglyMeasurable.integral_prod_left'.measurable

lemma lawCorr_abs (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (z : ℝ×ℝ) :
    |lawCorr ν z|≤1 := by
  unfold lawCorr
  refine abs_integral_le_integral_abs.trans ?_
  simp only [Paper3.FreePair.pair_abs,integral_const,probReal_univ,smul_eq_mul,mul_one,le_refl]

lemma lawCorr_symm (ν : Measure Paper3.Loop) (s t : ℝ) :
    lawCorr ν (s,t)=lawCorr ν (t,s) :=
  integral_congr_ae (ae_of_all _ fun w => by unfold Paper3.FreePair.pair; dsimp; ring)

lemma mismatch_integrable (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] (β r t : ℝ) :
    Integrable (fun w => QuantumLocal.mismatch β r (w,t)) ν :=
  (integrable_const (1:ℝ)).mono'
    ((QuantumLocal.mismatch_meas β r).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun w => by unfold QuantumLocal.mismatch; split <;> norm_num)

lemma lawCorr_shift (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (β r t : ℝ) :
    lawCorr ν (t,shifted β r t)=QuantumLocal.qcorr β r ν t := by
  have h (w : Paper3.Loop) : Paper3.FreePair.pair w (t,shifted β r t) =
      1-2*QuantumLocal.mismatch β r (w,t) := by
    rw [QuantumLocal.mismatch_eq_arc_integrand]
    ring
  simp_rw [lawCorr,h,QuantumLocal.qcorr]
  rw [integral_sub (integrable_const _) ((mismatch_integrable ν β r t).const_mul _),
    integral_const_mul,integral_const,probReal_univ,smul_eq_mul,one_mul]

/-- Original variance action of an arbitrary probability law, folded without
assuming time-stationarity of that law. -/
theorem lawAction_fold (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    {β : ℝ} (hβ : 0≤β) (p : ℕ) :
    lawAction β p ν =
      (1:ℝ)/2*(∫ r in Icc 0 (β/2), ∫ t in Icc 0 β, (QuantumLocal.qcorr β r ν t)^p) := by
  have hm := (lawCorr_meas ν).pow_const p
  have hb (z : ℝ×ℝ) : |lawCorr ν z^p|≤1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (lawCorr_abs ν z)
  have hs (s t : ℝ) : lawCorr ν (s,t)^p=lawCorr ν (t,s)^p := by rw [lawCorr_symm]
  unfold lawAction
  rw [fold_symmetric_circle hβ _ hm 1 hb hs]
  simp_rw [lawCorr_shift]
  ring

lemma corr_reflect (β Γ r : ℝ) : Paper3.FreePair.corr β Γ (β-r) = Paper3.FreePair.corr β Γ r := by
  unfold Paper3.FreePair.corr
  rw [show Γ*(β-2*(β-r))=-(Γ*(β-2*r)) by ring,Real.cosh_neg]

lemma actual_free_corr_shift {β Γ r t : ℝ} (hΓ : 0≤Γ)
    (hr : r∈Icc 0 β) (ht : t∈Icc 0 β) :
    QuantumLocal.qcorr β r (μ β Γ) t = c β Γ r := by
  letI := free_prob (ht.1.trans ht.2) hΓ
  rw [←lawCorr_shift]
  have hs : shifted β r t∈Icc 0 β := by
    unfold shifted
    split
    · rename_i h
      exact ⟨add_nonneg ht.1 hr.1,h⟩
    · rename_i h
      exact ⟨by linarith,by linarith [ht.2,hr.2]⟩
  unfold lawCorr
  change (∫ w, Paper3.FreePair.pair w (t,shifted β r t)
      ∂Paper3.FreePair.normalized β Γ)=_
  rw [Paper3.FreePair.actual_normalized_pair hΓ ht hs]
  unfold shifted
  split
  · rename_i H
    rw [show t+r-t=r by ring,abs_of_nonneg hr.1]
    rfl
  · rename_i H
    rw [show t+r-β-t=r-β by ring,abs_of_nonpos (sub_nonpos.2 hr.2),
        show -(r-β)=β-r by ring,corr_reflect]
    rfl

/-- The volume-first reference action is the same term in the original
strict quantum pressure target, without any replacement of ν. -/
theorem lawAction_free {β Γ : ℝ} (hβ : 0≤β) (hΓ : 0≤Γ) (p : ℕ) :
    lawAction β p (μ β Γ) = β/2 * I β Γ p :=
  by
    letI := free_prob hβ hΓ
    rw [lawAction_fold (μ β Γ) hβ p]
    have he (r : ℝ) (hr : r∈Icc 0 (β/2)) :
        (∫ t in Icc 0 β, (QuantumLocal.qcorr β r (μ β Γ) t)^p) = β*c β Γ r^p := by
      have hr' : r∈Icc 0 β := ⟨hr.1,hr.2.trans (by linarith)⟩
      have hh := setIntegral_congr_fun (μ:=volume) (f:=fun t => (QuantumLocal.qcorr β r (μ β Γ) t)^p)
        (g:=fun _ => (c β Γ r)^p) measurableSet_Icc (fun t ht => congrArg (fun z : ℝ => z^p) (actual_free_corr_shift hΓ hr' ht))
      rw [hh, setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hβ,sub_zero]
    rw [setIntegral_congr_fun measurableSet_Icc he,integral_const_mul,I,intervalIntegral.integral_of_le (by positivity),
       integral_Icc_eq_integral_Ioc]
    ring

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.lawAction_fold
#print axioms FiniteOrderHelper.QuantumScore.actual_free_corr_shift
