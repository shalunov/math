module
public import SKActualOptimalLeftQuadratic
public import SKWeakerMarkedWick

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SK

variable {β Γ t κ : ℝ} {D Y : Kern}

theorem exact_ring_field_penalty (hb : 0 < β) (ht : 0 < t) (Y : Kern) :
    circleScale β t*‖Y‖^2 = ‖ringField β t Y‖^2/(β^2*t^2) := by
  rw [ringField,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold circleScale;positivity)]
  unfold circleScale
  field_simp [hb.ne',ht.ne']; ring

/-- No nearby fixed point or actual nearby scalar equality is needed.
The weaker amplitude has an exact recovery competitor at the OLD
fixed linear field, from the checked Wick monotonicity. -/
theorem weaker_amp_scalar_growth_comparison (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht : 0 < t) (ht1 : t ≤ 1) (y : Y ∈ ampCenters Γ β t)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D)) :
    ringFree Γ β (ringField β 1 D)-‖ringField β 1 D‖^2/(β^2*t^2) ≤
      ringFree Γ β (ringField β t Y)-‖ringField β t Y‖^2/(β^2*t^2) := by
  have a := exact_smaller_amp_fixed_touch_competitor hg hb ht ht1 l
  have b := amplitude_upper hg hb ht y
  rw [exact_ring_field_penalty hb ht Y] at b
  exact a.trans b

/-- Sharp enough scalar growth along the chosen actual optimizing
field controls its displacement via the exact old-mark competitor.
The normalized curvature condition is β²κ<1. -/
theorem weaker_amp_field_rate_of_ring_growth (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht : 0 < t) (ht1 : t ≤ 1) (y : Y ∈ ampCenters Γ β t)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    (hk0 : 0 ≤ κ) (hk : β^2*κ < 1)
    (growth : ringFree Γ β (ringField β t Y) ≤ ringFree Γ β (ringField β 1 D) +
      inner ℝ (ringField β t Y-ringField β 1 D) D +
      κ*‖ringField β t Y-ringField β 1 D‖^2) :
    ‖ringField β t Y-ringField β 1 D‖ ≤ (2*β^2*‖D‖/(1-β^2*κ))*(1-t) := by
  let X := ringField β 1 D
  let W := ringField β t Y
  let u := ‖W-X‖
  let B := β^2*t^2
  have hp : 0 < B := by unfold B; positivity
  have hgap : 0 < 1-β^2*κ := sub_pos.mpr hk
  have p := weaker_amp_scalar_growth_comparison hg hb ht ht1 y l
  change ringFree Γ β X-‖X‖^2/B ≤ ringFree Γ β W-‖W‖^2/B at p
  change ringFree Γ β W ≤ ringFree Γ β X+inner ℝ (W-X) D+κ*u^2 at growth
  have q : (‖W‖^2-‖X‖^2)/B ≤ inner ℝ (W-X) D+κ*u^2 := by
    rw [sub_div]; linarith
  have m := (div_le_iff₀ hp).1 q
  have e : ‖W‖^2-‖X‖^2 = u^2+β^2*inner ℝ (W-X) D := by
    have v : ‖W‖^2-‖X‖^2 = u^2+2*inner ℝ (W-X) X := by
      unfold u
      rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq]
      ring
    rw [v, show X=(β^2/2) • D by unfold X ringField circleScale; ring_nf,
      real_inner_smul_right]
    ring
  rw [e] at m
  have hts : t^2≤1 := by simpa using pow_le_pow_left₀ ht.le ht1 2
  have hts0 : 0 ≤ 1-t^2 := sub_nonneg.mpr hts
  have hgeom : (1-B*κ)*u^2 ≤ β^2*(1-t^2)*(-inner ℝ (W-X) D) := by
    unfold B at m ⊢
    linarith
  have haux : β^2*t^2*κ ≤ β^2*κ := by
    have h := mul_le_mul_of_nonneg_right hts (mul_nonneg (sq_nonneg β) hk0)
    nlinarith
  have hgeom' : (1-β^2*κ)*u^2 ≤ β^2*(1-t^2)*(‖D‖*u) := by
    have a : (1-β^2*κ)*u^2 ≤ (1-B*κ)*u^2 :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left haux 1) (sq_nonneg u)
    have v : -inner ℝ (W-X) D ≤ ‖D‖*u := by
      simpa only [u,mul_comm] using
        (neg_le_abs (inner ℝ (W-X) D)).trans (abs_real_inner_le_norm (W-X) D)
    exact a.trans (hgeom.trans (mul_le_mul_of_nonneg_left v (mul_nonneg (sq_nonneg β) hts0)))
  have hlin : (1-β^2*κ)*u^2 ≤ (2*β^2*‖D‖)*(1-t)*u := by
    have v := mul_le_mul_of_nonneg_right (show 1+t≤2 by linarith) (sub_nonneg.mpr ht1)
    have v' := mul_le_mul_of_nonneg_left v
      (mul_nonneg (sq_nonneg β) (mul_nonneg (norm_nonneg D) (norm_nonneg (W-X))))
    nlinarith
  change u ≤ _
  by_cases hz : u=0
  · rw [hz]
    positivity
  · have hu : 0 < u := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [div_mul_eq_mul_div,le_div_iff₀' hgap]
    by_contra! z
    have c := mul_lt_mul_of_pos_right z hu
    nlinarith

/-- The precise growth gate for the actual smaller-amplitude pressures.
It only asks for at least one true optimizer along arbitrarily close
left points. No inference from scalar stationarity to membership is made. -/
def RingGrowthAtActualLeft (Γ β : ℝ) (D : Kern) (κ : ℝ) : Prop :=
  ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t,
    ringFree Γ β (ringField β t Y) ≤ ringFree Γ β (ringField β 1 D) +
      inner ℝ (ringField β t Y-ringField β 1 D) D +
      κ*‖ringField β t Y-ringField β 1 D‖^2

theorem actual_left_field_quadratic_of_wick_growth (hg : 0 ≤ Γ) (hb : 0 < β)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    (hk0 : 0 ≤ κ) (hk : β^2*κ < 1) (h : RingGrowthAtActualLeft Γ β D κ) :
    ActualLeftFieldQuadratic Γ β D := by
  let M := 2*β^2*‖D‖/(1-β^2*κ)
  have hs : Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (((tendsto_id (x:=𝓝 (1:ℝ))).const_sub 1).mono_left
      (nhdsWithin_le_nhds (s:=Set.Iio 1)))
  have hp : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  intro ε he
  have hsmall := (hs.const_mul (M^2)).eventually (gt_mem_nhds (show M^2*0<ε by simpa using he))
  refine (h.and_eventually (hp.and (eventually_mem_nhdsWithin.and hsmall))).mono ?_
  rintro t ⟨⟨Y,y,q⟩,ht,ht1,w⟩
  change t<1 at ht1
  change M^2*(1-t)<ε at w
  have hf := weaker_amp_field_rate_of_ring_growth hg hb ht ht1.le y l hk0 hk q
  have hh := pow_le_pow_left₀ (norm_nonneg _) hf 2
  change ‖ringField β t Y-ringField β 1 D‖^2 ≤ (M*(1-t))^2 at hh
  refine ⟨Y,y,hh.trans ?_⟩
  have i := mul_le_mul_of_nonneg_right w.le (sub_nonneg.mpr ht1.le)
  calc
    (M*(1-t))^2 = (M^2*(1-t))*(1-t) := by ring
    _ ≤ ε*(1-t) := i

end SK
end
end
#print axioms SK.exact_ring_field_penalty
#print axioms SK.weaker_amp_scalar_growth_comparison
#print axioms SK.weaker_amp_field_rate_of_ring_growth
#print axioms SK.actual_left_field_quadratic_of_wick_growth
