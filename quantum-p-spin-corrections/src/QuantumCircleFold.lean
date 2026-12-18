module

public import QuantumScoreDefinition
public import Paper3.Profiles
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory Set
open scoped Interval
namespace FiniteOrderHelper.QuantumScore
open Paper3.FreePair.Circle

private lemma bounded_interval {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ)
    (hM : ∀ t, |f t|≤M) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hM t)

theorem circle_rotate_integral {L d : ℝ} (hL : 0≤L) (hd : d ∈ Icc 0 L)
    {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ t, |f t|≤M) :
    (∫ t in (0:ℝ)..L, f (shifted L d t)) = ∫ t in (0:ℝ)..L, f t := by
  have hmid1 : 0≤L-d := sub_nonneg.2 hd.2
  have hmid2 : L-d≤L := by linarith [hd.1]
  have hshift : Measurable (fun t => f (shifted L d t)) := hf.comp ((circle_meas L).comp (measurable_const.prodMk measurable_id))
  have hBd : ∀ t, |f (shifted L d t)| ≤ M := fun t => hM _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (bounded_interval hshift M hBd 0 (L-d)) (bounded_interval hshift M hBd (L-d) L)]
  have hfirst : (∫ t in (0:ℝ)..L-d, f (shifted L d t)) =
      ∫ t in (0:ℝ)..L-d, f (t+d) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hmid1
    intro t ht
    have ht' : t+d≤L := by linarith [ht.2]
    simp [shifted,ht']
  have hsecond : (∫ t in L-d..L, f (shifted L d t)) =
      ∫ t in L-d..L, f (t+(d-L)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hmid2
    intro t ht
    have ht' : ¬ t+d≤L := by linarith [ht.1]
    change f (if t+d≤L then t+d else t+d-L) = f (t+(d-L))
    rw [if_neg ht',show t+d-L=t+(d-L) by ring]
  rw [hfirst,hsecond,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_right]
  rw [zero_add,sub_add_cancel,show L-d+(d-L)=0 by ring,show L+(d-L)=d by ring,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (bounded_interval hf M hM 0 d)
    (bounded_interval hf M hM d L)

lemma rotate_reverse {L r t : ℝ} (ht : t ∈ Ioo 0 L) (hr : r ∈ Icc 0 L) :
    shifted L (L-r) (shifted L r t) = t := by
  have h1 := ht.1
  have h2 := ht.2
  unfold shifted
  split
  · rename_i h
    split
    · rename_i H
      exfalso
      linarith
    · ring
  · rename_i h
    have H : t+r-L+(L-r)≤L := by linarith
    rw [if_pos H]
    ring

theorem circle_rotate_setIntegral {L d : ℝ} (hL : 0≤L) (hd : d∈Icc 0 L)
    {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ t, |f t|≤M) :
    (∫ t in Icc 0 L, f (shifted L d t)) = ∫ t in Icc 0 L, f t := by
  simp_rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hL]
  exact circle_rotate_integral hL hd hf M hM

/-- Fold ANY bounded measurable symmetric two-time law, not merely a
stationary law. Endpoint choices do not affect the Lebesgue integrals. -/
theorem fold_symmetric_circle {L : ℝ} (hL : 0≤L)
    (A : ℝ×ℝ → ℝ) (hA : Measurable A) (M : ℝ)
    (hBd : ∀ z, |A z|≤M) (hSym : ∀ s t, A (s,t)=A (t,s)) :
    (∫ z, A z ∂(Paper3.Thermo.area L)) =
      2*(∫ r in Icc 0 (L/2), ∫ s in Icc 0 L, A (s,shifted L r s)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 L)
  let W : ℝ×ℝ → ℝ := fun z => A (z.2,shifted L z.1 z.2)
  let H : ℝ → ℝ := fun r => ∫ s, W (r,s) ∂μ
  have hW : Measurable W := hA.comp (measurable_snd.prodMk (circle_meas L))
  have hH : Measurable H := hW.stronglyMeasurable.integral_prod_right'.measurable
  have hAbs (r : ℝ) : |H r|≤L*M := by
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono_of_nonneg (μ:=μ) (f:=fun t => |W (r,t)|)
      (ae_of_all _ fun _ => abs_nonneg _) (integrable_const M)
      (ae_of_all _ fun t => hBd (t,shifted L r t))
    rw [integral_const, smul_eq_mul] at h
    exact h.trans_eq (by simp [μ,Real.volume_real_Icc_of_le hL])
  have hIntA : Integrable A (μ.prod μ) :=
    (integrable_const M).mono' hA.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hBd z)
  have hIntW : Integrable W (μ.prod μ) :=
    (integrable_const M).mono' hW.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,W] using hBd (z.2,shifted L z.1 z.2))
  have hWhole : (∫ z, A z ∂(Paper3.Thermo.area L)) = (∫ r, H r ∂μ) := by
    change (∫ z, A z ∂(μ.prod μ)) = _
    rw [integral_prod _ hIntA]
    have he : (∫ s, ∫ r, A (s,r) ∂μ ∂μ) =
        ∫ s, ∫ r, W (r,s) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ s ∂μ, s∈Icc 0 L from ae_restrict_mem measurableSet_Icc] with s hs
      have hm : Measurable (fun r : ℝ => A (s,r)) := hA.comp (measurable_const.prodMk measurable_id)
      have H := (circle_rotate_setIntegral hL hs hm M (fun r => hBd (s,r))).symm
      simpa only [μ,W,shifted,add_comm] using H
    rw [he]
    exact integral_integral_swap (f := fun s r => W (r,s)) hIntW.swap
  have hSymH (r : ℝ) (hr : r∈Icc 0 L) : H r=H (L-r) := by
    have hg : Measurable (fun s : ℝ => A (s,shifted L (L-r) s)) :=
      hA.comp (measurable_id.prodMk ((circle_meas L).comp (measurable_const.prodMk measurable_id)))
    have hrot := circle_rotate_setIntegral hL hr hg M (fun s => hBd _)
    change (∫ t in Icc 0 L, A (shifted L r t,shifted L (L-r) (shifted L r t))) = H (L-r) at hrot
    rw [←hrot]
    apply integral_congr_ae
    have hmu : ∀ᵐ t ∂μ, t∈Ioo 0 L := by
      change ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) L), t∈Ioo 0 L
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmu] with t ht
    rw [rotate_reverse ht hr]
    exact hSym _ _
  rw [hWhole]
  have hHalf : (∫ r in L/2..L, H r) = (∫ r in (0:ℝ)..L/2, H r) := by
    have h := intervalIntegral.integral_comp_sub_left H (a:=0) (b:=L/2) L
    rw [show L-L/2=L/2 by ring,sub_zero] at h
    rw [←h]
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity : 0≤L/2)
    intro r hr
    exact (hSymH r ⟨hr.1.le,(hr.2.trans_le (by linarith)).le⟩).symm
  change (∫ r in Icc 0 L, H r) = 2*(∫ r in Icc 0 (L/2), H r)
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    ← intervalIntegral.integral_of_le (show 0≤L/2 by positivity)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (bounded_interval hH (L*M) hAbs 0 (L/2))
    (bounded_interval hH (L*M) hAbs (L/2) L),hHalf]
  ring


end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.fold_symmetric_circle
