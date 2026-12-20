module

public import SKFockBareTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace SKFock

open MeasureTheory Set Filter
open scoped Topology

/-- Unscaled folded exponential shape on one period. The physical bath
contribution is g² times this function, not g²/Ω times this function. -/
noncomputable def foldedOsc (Ω β t : ℝ) : ℝ :=
  (Real.exp (-Ω*t)+Real.exp (-Ω*(β-t)))/(1-Real.exp (-Ω*β))

theorem foldedOsc_denom_pos {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 0<β) :
    0 < 1-Real.exp (-Ω*β) := by
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  nlinarith

theorem foldedOsc_nonneg {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 0<β) (t : ℝ) :
    0 ≤ foldedOsc Ω β t :=
  div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (foldedOsc_denom_pos hΩ hβ).le

theorem foldedOsc_reflection (Ω β t : ℝ) : foldedOsc Ω β (β-t) = foldedOsc Ω β t := by
  unfold foldedOsc
  rw [sub_sub_cancel,add_comm]

theorem foldedOsc_antitone {Ω Ω' β t : ℝ} (hΩ : 0<Ω) (hle : Ω≤Ω') (hβ : 0<β)
    (ht : 0≤t) (hbt : t≤β) : foldedOsc Ω' β t ≤ foldedOsc Ω β t := by
  apply (div_le_div_iff₀ (foldedOsc_denom_pos (hΩ.trans_le hle) hβ)
    (foldedOsc_denom_pos hΩ hβ)).mpr
  have htans (s : ℝ) (hs : 0≤s) : Real.exp (-Ω'*s) ≤ Real.exp (-Ω*s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) hs)
  exact mul_le_mul (add_le_add (htans t ht) (htans (β-t) (sub_nonneg.mpr hbt)))
    (sub_le_sub_left (htans β hβ.le) 1) (foldedOsc_denom_pos hΩ hβ).le
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem foldedOsc_uniform_bound {Ω β t : ℝ} (hΩ : 0<Ω) (hβ : 0<β)
    (ht : 0≤t) (ht' : t≤β) : foldedOsc Ω β t ≤ 2*(1+1/(Ω*β)) := by
  have ha : 0<Ω*β := mul_pos hΩ hβ
  have hd := foldedOsc_denom_pos hΩ hβ
  have hl : (1+Ω*β)*Real.exp (-Ω*β) ≤ 1 := by
    have h := Real.add_one_le_exp (Ω*β)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hx : 1/(1-Real.exp (-Ω*β)) ≤ 1+1/(Ω*β) := by
    apply (div_le_iff₀ hd).mpr
    have hh : (1+1/(Ω*β))*(1-Real.exp (-Ω*β))* (Ω*β) =
        (1+Ω*β)*(1-Real.exp (-Ω*β)) := by
      field_simp
      ring
    apply le_of_mul_le_mul_right _ ha
    rw [hh]
    nlinarith
  have H (s : ℝ) (hs : 0≤s) : Real.exp (-Ω*s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΩ.le) hs)
  unfold foldedOsc
  calc
    _ ≤ 2/(1-Real.exp (-Ω*β)) := div_le_div_of_nonneg_right
      (by linarith [H t ht, H (β-t) (sub_nonneg.mpr ht')]) hd.le
    _ = 2*(1/(1-Real.exp (-Ω*β))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by norm_num)

theorem foldedOsc_integral {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 0<β) :
    (∫ t in 0..β, foldedOsc Ω β t) = 2/Ω := by
  let F (t : ℝ) := (Real.exp (-Ω*(β-t))-Real.exp (-Ω*t))/Ω
  have hd (t : ℝ) : HasDerivAt F (Real.exp (-Ω*t)+Real.exp (-Ω*(β-t))) t := by
    have hl : HasDerivAt (fun s : ℝ => -Ω*(β-s)) Ω t := by
      have h := ((hasDerivAt_id t).const_sub β).const_mul (-Ω)
      simpa only [mul_neg, neg_mul, mul_one, neg_neg, id_eq] using h
    have hr : HasDerivAt (fun s : ℝ => -Ω*s) (-Ω) t := (hasDerivAt_id' t).const_mul _ |>.congr_deriv (by ring)
    refine ((hl.exp.sub hr.exp).div_const Ω).congr_deriv ?_
    field_simp [hΩ.ne']
    ring
  have hi : IntervalIntegrable (fun t => Real.exp (-Ω*t)+Real.exp (-Ω*(β-t))) volume 0 β :=
    (show Continuous (fun t : ℝ => Real.exp (-Ω*t)+Real.exp (-Ω*(β-t))) by fun_prop).intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  have hF : F β - F 0 = 2*(1-Real.exp (-Ω*β))/Ω := by
    unfold F
    simp only [sub_self,mul_zero,Real.exp_zero,sub_zero]
    ring
  let D := 1-Real.exp (-Ω*β)
  have hD : 0<D := foldedOsc_denom_pos hΩ hβ
  calc
    _ = (∫ t in 0..β, Real.exp (-Ω*t)+Real.exp (-Ω*(β-t)))*D⁻¹ := by
      unfold foldedOsc
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const]
    _ = (2*D/Ω)*D⁻¹ := by rw [hh,hF]
    _ = (2/Ω)*(D*D⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hD.ne',mul_one]

noncomputable def physicalCutoffPhase (β t : ℝ) : ℝ := β * Int.fract (t/β)

theorem physicalCutoffPhase_range {β : ℝ} (hb : 0<β) (t : ℝ) :
    0 ≤ physicalCutoffPhase β t ∧ physicalCutoffPhase β t < β := by
  exact ⟨mul_nonneg hb.le (Int.fract_nonneg _),
    (mul_lt_mul_of_pos_left (Int.fract_lt_one _) hb).trans_eq (mul_one β)⟩

theorem physicalCutoffPhase_period (β : ℝ) (hb : 0<β) :
    Function.Periodic (physicalCutoffPhase β) β := by
  intro t
  unfold physicalCutoffPhase
  rw [add_div, div_self hb.ne', Int.fract_add_one]

theorem physicalCutoffPhase_eq {β : ℝ} (hb : 0<β) {t : ℝ}
    (ht : 0≤t) (hbt : t<β) : physicalCutoffPhase β t = t := by
  unfold physicalCutoffPhase
  rw [Int.fract_eq_self.mpr ⟨div_nonneg ht hb.le,(div_lt_one hb).mpr hbt⟩]
  field_simp

noncomputable def periodicOsc (Ω β t : ℝ) : ℝ := foldedOsc Ω β (physicalCutoffPhase β t)

theorem periodicOsc_period (Ω β : ℝ) (hb : 0<β) : Function.Periodic (periodicOsc Ω β) β :=
  fun t => congrArg (foldedOsc Ω β) (physicalCutoffPhase_period β hb t)

theorem periodicOsc_even (Ω β : ℝ) (_hb : 0<β) : Function.Even (periodicOsc Ω β) := by
  intro t
  unfold periodicOsc physicalCutoffPhase
  rw [neg_div]
  by_cases hx : Int.fract (t/β) = 0
  · rw [Int.fract_neg_eq_zero.mpr hx,hx]
  · rw [Int.fract_neg hx,mul_sub,mul_one,foldedOsc_reflection]

theorem periodicOsc_agree (Ω β t : ℝ) (hb : 0<β) (ht : t ∈ Icc (0:ℝ) β) :
    periodicOsc Ω β t = foldedOsc Ω β t := by
  rcases ht.2.eq_or_lt with he|he
  · subst t
    unfold periodicOsc physicalCutoffPhase
    have hEnds : foldedOsc Ω β β = foldedOsc Ω β 0 := by
      simpa only [sub_zero] using (foldedOsc_reflection Ω β 0)
    rw [div_self hb.ne',show Int.fract (1:ℝ)=0 by simp [Int.fract],mul_zero,hEnds]
  · rw [periodicOsc,physicalCutoffPhase_eq hb ht.1 he]

theorem periodicOsc_integral {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) :
    (∫ t in 0..β, periodicOsc Ω β t) = 2/Ω := by
  rw [← foldedOsc_integral hΩ hb]
  apply intervalIntegral.integral_congr
  intro t ht
  exact periodicOsc_agree Ω β t hb (by simpa only [uIcc_of_le hb.le] using ht)

end SKFock

#print axioms SKFock.foldedOsc_antitone
#print axioms SKFock.periodicOsc_integral
