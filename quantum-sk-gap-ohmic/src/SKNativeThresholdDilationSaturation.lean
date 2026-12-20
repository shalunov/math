module
public import SKNativeThresholdScale
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Topology Classical
namespace SKCold

/-- As a slows down to identity, the output mass am and the input
mass m/a satisfy the same verified small-margin ordered criterion. -/
theorem ordered_dilated_saturation_room {m r : ℝ} (hm : 0≤m) (hm1 : m<1) (hr : 1<r) :
    ∃ a b : ℝ, 1<a ∧ a<r ∧ m/a<b ∧ b<1 ∧ a*m≤b/(1+b*(b-m/a)) := by
  obtain ⟨b,hmb,hb,hRoom⟩ := ordered_saturation_room hm hm1
  let f := fun a : ℝ=>b-a*m*(1+b*(b-m/a))
  have hden : 0<1+b*(b-m) := by
    have hmul := mul_nonneg (hm.trans hmb.le) (sub_nonneg.mpr hmb.le)
    linarith
  have hf1 : 0<f 1 := by
    have h := (lt_div_iff₀ hden).mp hRoom
    simp only [f,one_mul,div_one]
    linarith
  have hf : ContinuousAt f 1 :=
    continuousAt_const.sub
      ((continuousAt_id.mul continuousAt_const).mul
        (continuousAt_const.add
          (continuousAt_const.mul (continuousAt_const.sub
            (continuousAt_const.div continuousAt_id one_ne_zero)))))
  have hev : ∀ᶠ a in 𝓝[>] (1:ℝ),0<f a :=
    (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hf1)
  have hevr : ∀ᶠ a in 𝓝[>] (1:ℝ),a<r := nhdsWithin_le_nhds (gt_mem_nhds hr)
  have heva : ∀ᶠ a in 𝓝[>] (1:ℝ),1<a := self_mem_nhdsWithin
  obtain ⟨a,haf,har,ha1⟩ := (hev.and (hevr.and heva)).exists
  have hsmall := (div_le_self hm ha1.le).trans_lt hmb
  have hden' : 0<1+b*(b-m/a) := by
    have hmul := mul_nonneg (hm.trans hmb.le) (sub_nonneg.mpr hsmall.le)
    linarith
  exact ⟨a,b,ha1,har,hsmall,hb,(le_div_iff₀ hden').mpr (sub_nonneg.mp haf.le)⟩

theorem scaledBath_mass {b : ℝ} (hb : b∈Icc (0:ℝ) 1) (C : ColdIterBath) :
    lineMass (colderScale b hb C)=b*lineMass C := by
  exact integral_const_mul _ _

theorem inverse_dilateBath {a : ℝ} (ha : 0<a) (C : ColdIterBath) :
    coldDilate a (coldDilate a⁻¹ C)=C := by
  apply Subtype.ext
  funext t
  change C.val (a⁻¹*(a*t))=C.val t
  rw [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]

/-- Saturation of the original least line law needs no rate derivative,
joint rate/window continuity, or signed contraction. The exact
inverse-time-scaled anchor at Γ/a has mass m/a, and its actual physical
image has mass am. -/
theorem physical_cap_strict_opens_left_by_dilation
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (prior : ∀ r>0,RateP r (μ r)) (hSize : ∀ r>0,ContainingWindowSizeMono (μ r)) (hOrd : ∀ r>1,OrderedLineMass (μ r))
    {r : ℝ} (hr : 1<r) (hI : Integrable (physicalLineLeast (μ r)).val)
    (hM : lineMass (physicalLineLeast (μ r))<1) :
    ∃ s : ℝ, 1<s ∧ s<r ∧ CappedPhysicalLine (μ s) := by
  let C := physicalLineLeast (μ r)
  let m := lineMass C
  have hr0 := zero_lt_one.trans hr
  have hN := physicalLineLeast_nonneg (prior r hr0) hr0
  obtain ⟨a,b,ha,hAr,hmb,hb,hRoom⟩ := ordered_dilated_saturation_room (lineMass_nonneg hN) hM hr
  let s := r/a
  have ha0 := zero_lt_one.trans ha
  have hs1 : 1<s := (lt_div_iff₀ ha0).mpr (by simpa only [one_mul] using hAr)
  have hs0 := zero_lt_one.trans hs1
  have hsr : s<r := (div_lt_iff₀ ha0).mpr (by simpa only [mul_one] using mul_lt_mul_of_pos_left ha hr0)
  have hAs : a*s=r := (mul_comm a s).trans (div_mul_cancel₀ r ha0.ne')
  let J := coldDilate a⁻¹ C
  let d := a⁻¹*a⁻¹
  have hd : d∈Icc (0:ℝ) 1 := ⟨by dsimp [d]; positivity,
    mul_le_one₀ (inv_le_one_of_one_le₀ ha.le) (inv_nonneg.mpr ha0.le) (inv_le_one_of_one_le₀ ha.le)⟩
  let D := colderScale d hd J
  have hJn (t : ℝ) : 0≤J.val t := hN (a⁻¹*t)
  have hDn (t : ℝ) : 0≤D.val t := mul_nonneg hd.1 (hJn t)
  have hJI := coldDilate_integrable (inv_pos.mpr ha0) hI
  have hDI : Integrable D.val := hJI.const_mul d
  have hScaled : RateP (a*s) (μ r) := by rw [hAs]; exact prior r hr0
  have hDyn : physicalFreeLineUpdate (μ s) D=J := by
    apply Subtype.ext
    funext t
    have ht : a*(t/a)=t := (mul_comm _ _).trans (div_mul_cancel₀ t ha0.ne')
    have h := physicalFreeLineUpdate_dilate_eq (prior s hs0) hScaled hs0 ha.le (hSize s hs0) hJn (t/a)
    change (physicalFreeLineUpdate (μ r) (coldDilate a J)).val (t/a)=
      (physicalFreeLineUpdate (μ s) D).val (a*(t/a)) at h
    rw [show coldDilate a J=C from inverse_dilateBath ha0 C,ht,physicalLineLeast_fixed (prior r hr0) hr0] at h
    change (physicalFreeLineUpdate (μ s) D).val t=C.val (a⁻¹*t)
    simpa only [div_eq_mul_inv,mul_comm t a⁻¹] using h.symm
  have hMJ : lineMass J=a*m := by
    rw [show lineMass J=lineMass C/a⁻¹ from coldDilate_mass C (inv_pos.mpr ha0),div_inv_eq_mul]
    exact mul_comm m a
  have hMD : lineMass D=m/a := by
    rw [show lineMass D=d*lineMass J from scaledBath_mass hd J,hMJ]
    dsimp [d]
    field_simp [ha0.ne']
  have hSub (t : ℝ) : D.val t≤(physicalFreeLineUpdate (μ s) D).val t := by
    rw [hDyn]
    exact mul_le_of_le_one_left (hJn t) hd.2
  have h : Integrable (physicalLineLeast (μ s)).val ∧ lineMass (physicalLineLeast (μ s))≤b := by
    apply physicalLineLeast_mass_cap_of_strict_anchor (prior s hs0) hs0 (hOrd s hs1) hDn hDI
      (by rw [hMD]; exact hmb) hb.le hSub
    rwa [hDyn,hMJ,hMD]
  exact ⟨s,hs1,hsr,h.1,h.2.trans hb.le⟩

end SKCold
end
#print axioms SKCold.ordered_dilated_saturation_room
#print axioms SKCold.physical_cap_strict_opens_left_by_dilation
