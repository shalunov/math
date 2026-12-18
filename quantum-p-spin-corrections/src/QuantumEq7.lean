module

public import QuantumWeightedTV
public import QuantumIntegrate
public import QuantumLoopEvent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal
namespace FiniteOrderHelper.QuantumLocal
open JumpVariance

noncomputable def circleNext (β r t : ℝ) : ℝ :=
  if t+r ≤ β then t+r else t+r-β

lemma circleNext_meas (β r : ℝ) : Measurable (circleNext β r) := by
  exact Measurable.ite (measurableSet_le (measurable_id.add_const r) measurable_const)
    (measurable_id.add_const r) ((measurable_id.add_const r).sub_const β)

noncomputable def mismatch (β r : ℝ) (z : Paper3.Loop × ℝ) : ℝ :=
  if Paper3.value z.1 z.2 ≠ Paper3.value z.1 (circleNext β r z.2) then 1 else 0

lemma mismatch_meas (β r : ℝ) : Measurable (mismatch β r) := by
  exact Measurable.ite
    (measurableSet_eq_fun Paper3.measurable_value
      (Paper3.measurable_value.comp (measurable_fst.prodMk
        ((circleNext_meas β r).comp measurable_snd)))).compl measurable_const measurable_const

noncomputable def qcorr (β r : ℝ) (ν : Measure Paper3.Loop) (t : ℝ) : ℝ :=
  1-2*(∫ w, mismatch β r (w,t) ∂ν)

theorem actual_count_exp_second_moment {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Integrable (fun w => (J w)^2*Real.exp (J w)) (μ β Γ) := by
  letI := free_prob hβ hΓ
  have hu : integrableExpSet J (μ β Γ) = Set.univ := Set.eq_univ_of_forall fun v => by
    apply mgf_pos_iff.mp
    rw [count_mgf hβ hΓ]
    exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hi : (1:ℝ) ∈ interior (integrableExpSet J (μ β Γ)) := by simp [hu]
  simpa only [one_mul] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi 2

/-- FiniteOrder §5 equation (7), at fixed β, Γ for the actual normalized
one-site law. The only supplied geometric input is the individual-loop arc
coverage bound. No entropy expansion or optimizers are assumed. -/
theorem eq7_from_arc_bound {β Γ r : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hr : 0 ≤ r)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (μ β Γ) ≠ ⊤) (hsmall : (klDiv ν (μ β Γ)).toReal ≤ 1)
    (hArc : ∀ᵐ w ∂(μ β Γ), (∫ t in Icc 0 β, mismatch β r (w,t)) ≤ r*J w) :
    (∫ t in Icc 0 β, |qcorr β r ν t-qcorr β r (μ β Γ) t|) ≤
      2*r*(1+2*(∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ))) *
      Real.sqrt ((klDiv ν (μ β Γ)).toReal) := by
  letI := free_prob hβ hΓ
  obtain ⟨hAC,hInt⟩ := klDiv_ne_top_iff.mp hfin
  let D := (klDiv ν (μ β Γ)).toReal
  let M := ∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ)
  rcases eq_or_lt_of_le (show 0 ≤ D from ENNReal.toReal_nonneg) with h0|h0
  · have hzero : klDiv ν (μ β Γ) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right hfin
    rw [klDiv_eq_zero_iff.mp hzero]
    simp
  · have hη := Real.sqrt_pos.2 h0
    have hη1 : Real.sqrt D ≤ 1 := by simpa using Real.sqrt_le_sqrt hsmall
    have hMom := actual_count_exp_second_moment hβ hΓ
    obtain ⟨hI,hTV⟩ := weighted_tv_bound hAC hInt J_meas
      (fun w => by unfold J; positivity) hMom hη hη1
    have hn (z : Paper3.Loop × ℝ) : 0 ≤ mismatch β r z := by unfold mismatch; split <;> norm_num
    have h1 (z : Paper3.Loop × ℝ) : mismatch β r z ≤ 1 := by unfold mismatch; split <;> norm_num
    have hu := integrated_mismatch (τ := volume.restrict (Icc 0 β)) hAC (mismatch_meas β r)
        hn h1 J r hArc hI
    have hrew (t : ℝ) : |qcorr β r ν t-qcorr β r (μ β Γ) t| =
        2*|(∫ w, mismatch β r (w,t) ∂ν)-(∫ w, mismatch β r (w,t) ∂(μ β Γ))| := by
      unfold qcorr
      rw [show 1-2*(∫ w, mismatch β r (w,t) ∂ν) -
         (1-2*(∫ w, mismatch β r (w,t) ∂(μ β Γ))) =
         (-2)*((∫ w, mismatch β r (w,t) ∂ν)-(∫ w, mismatch β r (w,t) ∂(μ β Γ))) by ring,
         abs_mul,show |(-2:ℝ)|=2 by norm_num]
    simp_rw [hrew]
    refine hu.trans ?_
    have hsq := Real.sq_sqrt h0.le
    have hTV' : (∫ w, J w* |(ν.rnDeriv (μ β Γ) w).toReal-1| ∂(μ β Γ)) ≤
        (1+2*M)*Real.sqrt D := by
      apply (le_of_mul_le_mul_left ?_ hη)
      change Real.sqrt D*(∫ w, J w* |(ν.rnDeriv (μ β Γ) w).toReal-1| ∂(μ β Γ)) ≤ _
      suffices hs : Real.sqrt D*((1+2*M)*Real.sqrt D) = D+2*(Real.sqrt D)^2*M by simpa only [hs] using hTV
      nlinarith only [hsq]
    convert mul_le_mul_of_nonneg_left hTV' (show 0≤2*r by positivity) using 1 <;> ring

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.eq7_from_arc_bound
