module
public import SKR102CanonicalRingIteration

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β t χ : ℝ} {D Y : Kern}

theorem r102_ring_cov_symmetric (Γ β : ℝ) (K : Kern) (u : ℝ × ℝ) :
    r102RingCov Γ β K u.swap = r102RingCov Γ β K u := by
  unfold r102RingCov
  congr 1
  funext p
  unfold crossQ overlap
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem r102_canonical_ordered_mark (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hY : ∀ᵐ u ∂clock2, 0 ≤ Y u ∧ Y u ≤ D u) :
    (∀ᵐ u ∂clock2, 0 ≤ ringField β t Y u) ∧
      (∀ᵐ u ∂clock2, ringField β t Y u ≤ ringField β 1 D u) := by
  let a := 2*circleScale β t
  let b := 2*circleScale β 1
  have ha : 0 ≤ a := by unfold a circleScale; positivity
  have hb : 0 ≤ b := by unfold b circleScale; positivity
  have hle : a ≤ b := by
    have h : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
    have q := mul_le_mul_of_nonneg_left h (sq_nonneg β)
    unfold a b circleScale
    simp only [one_pow,mul_one]
    linarith
  constructor
  · filter_upwards [hY,Lp.coeFn_smul a Y] with u h ex
    change ringField β t Y u = a*Y u at ex
    rw [ex]
    exact mul_nonneg ha h.1
  · filter_upwards [hY,Lp.coeFn_smul a Y,Lp.coeFn_smul b D] with u h ex ey
    change ringField β t Y u = a*Y u at ex
    change ringField β 1 D u = b*D u at ey
    rw [ex,ey]
    exact (mul_le_mul_of_nonneg_right hle h.1).trans (mul_le_mul_of_nonneg_left h.2 hb)

theorem r102_positive_contrast_symmetric {J L : Kern} {F G : (ℝ × ℝ) → ℝ}
    (hf : J=ᵐ[clock2] F) (hg : L=ᵐ[clock2] G)
    (ef : ∀ u, F u.swap=F u) (eg : ∀ u, G u.swap=G u) :
    ∀ᵐ u ∂clock2, max 0 (J u-L u)=max 0 (J u.swap-L u.swap) := by
  have s := (Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving
  filter_upwards [hf,hg,s.ae_eq_comp hf,s.ae_eq_comp hg] with u a b c d
  change J u.swap=F u.swap at c
  change L u.swap=G u.swap at d
  rw [a,b,c,d,ef,eg]

/-- One sup-error improvement using only the strict base's stationary
row and column. No periodic profile, translation invariance, or
smoothness is assumed for the smaller actual covariance itself. -/
theorem r102_ae_ordered_step (hg : 0 < Γ) (hb : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hχ0 : 0 ≤ χ) {c : ℝ → ℝ} (hc : Measurable c) (pc : Function.Periodic c β)
    (cn : ∀ x, 0 ≤ c x) (cap : ∀ x, c x ≤ 1) (mass : (∫ v in 0..β, c v) ≤ χ)
    (base : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y = r102CircleDyad β c y)
    (Dfix : r102CanonicalRingMap Γ β 1 hg.le hb D=D)
    (Yfix : r102CanonicalRingMap Γ β t hg.le hb Y=Y)
    (hY : ∀ᵐ u ∂clock2, 0 ≤ Y u ∧ Y u ≤ D u)
    {δ : ℝ} (hδ : 0 ≤ δ) (d : ∀ᵐ u ∂clock2, D u-Y u ≤ δ) :
    ∀ᵐ u ∂clock2, D u-Y u ≤ χ^2*((1-t^2)+t^2*δ) := by
  let S : Kern := t^2 • Y
  let U : (ℝ × ℝ) → ℝ := r102RingCov Γ β (ringField β 1 D)
  let V : (ℝ × ℝ) → ℝ := r102RingCov Γ β (ringField β t Y)
  let W : (ℝ × ℝ) → ℝ := fun u => max 0 (D u-S u)
  let η := (1-t^2)+t^2*δ
  have t2 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
  have hη : 0 ≤ η := add_nonneg (sub_nonneg.mpr t2) (mul_nonneg (sq_nonneg _) hδ)
  have dU : D=ᵐ[clock2] U := by simpa only [Dfix] using r102_canonical_map_ae hg.le hb 1 D
  have yV : Y=ᵐ[clock2] V := by simpa only [Yfix] using r102_canonical_map_ae hg.le hb t Y
  have sV : S=ᵐ[clock2] fun u => t^2 * V u := by
    filter_upwards [Lp.coeFn_smul (t^2) Y,yV] with u a b
    change S u=t^2*Y u at a
    rw [a,b]
  have symm := r102_positive_contrast_symmetric dU sV
    (r102_ring_cov_symmetric Γ β (ringField β 1 D))
    (fun u => congrArg (t^2 * ·) (r102_ring_cov_symmetric Γ β (ringField β t Y) u))
  have mark := r102_canonical_ordered_mark (β:=β) ht0 ht1 hY
  have hf := r102_actual_ordered_finite hg hb mark.1 mark.2 r102_exact_ordered_current
  have hF : R102FiniteComparator Γ β 0 (r102OrdinaryMark β D) (r102OrdinaryMark β S) := by
    rw [r102_mark_field_identification_one,r102_mark_field_identification]
    exact hf
  have wlim : ∀ᵐ u ∂clock2, W u ≤ η := by
    filter_upwards [dU,ae_clock,d,Lp.coeFn_smul (t^2) Y] with u a b e f
    change S u=t^2*Y u at f
    have du : D u≤1 := a.trans_le (le_of_eq_of_le (base u b.1 b.2) (cap _))
    change max 0 (D u-S u) ≤ η
    rw [f]
    apply max_le hη
    change D u-t^2*Y u ≤ (1-t^2)+t^2*δ
    have h1 := mul_le_mul_of_nonneg_left du (sub_nonneg.mpr t2)
    have h2 := mul_le_mul_of_nonneg_left e (sq_nonneg t)
    linarith
  have xi (x z : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
      (∫ u, V (x,u.1)*W u*U (u.2,z) ∂clock2) ≤
        ∫ u, r102CircleDyad β c (x,u.1)*η*r102CircleDyad β c (u.2,z) ∂clock2 := by
    let a := fun j : ℝ => r102CircleDyad β c (x,j)
    let b := fun j : ℝ => r102CircleDyad β c (j,z)
    have ma : Measurable a := (r102_circle_dyad_meas hc).comp
      (measurable_const.prodMk measurable_id)
    have mb : Measurable b := (r102_circle_dyad_meas hc).comp
      (measurable_id.prodMk measurable_const)
    have mv : Measurable (fun u : ℝ × ℝ => V (x,u.1)) :=
      (r102_ring_cov_meas hg.le hb _).comp (measurable_const.prodMk measurable_fst)
    have mu : Measurable (fun u : ℝ × ℝ => U (u.2,z)) :=
      (r102_ring_cov_meas hg.le hb _).comp (measurable_snd.prodMk measurable_const)
    have hw := r102_pos_mark_integrable D S
    have il : Integrable (fun u => V (x,u.1)*W u*U (u.2,z)) clock2 := by
      apply hw.abs.mono' ((mv.aestronglyMeasurable.mul hw.aestronglyMeasurable).mul
        mu.aestronglyMeasurable)
      refine Eventually.of_forall fun u => ?_
      change ‖V (x,u.1)*W u*U (u.2,z)‖ ≤ |W u|
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (r102_ring_cov_abs_le_one hg.le hb _ (u.2,z))).trans
        (mul_le_of_le_one_left (abs_nonneg _) (r102_ring_cov_abs_le_one hg.le hb _ (x,u.1)))
    have ir : Integrable (fun u => a u.1*η*b u.2) clock2 := by
      apply (integrable_const η).mono'
        ((((ma.comp measurable_fst).mul measurable_const).mul (mb.comp measurable_snd)).aestronglyMeasurable)
      refine Eventually.of_forall fun u => ?_
      change ‖a u.1*η*b u.2‖ ≤ η
      have na : 0 ≤ a u.1 := cn _
      have nb : 0 ≤ b u.2 := cn _
      have ha : a u.1 ≤ 1 := cap _
      have hb' : b u.2 ≤ 1 := cap _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg na hη) nb)]
      exact (mul_le_of_le_one_right (mul_nonneg na hη) hb').trans
        (mul_le_of_le_one_left hη ha)
    apply integral_mono_ae il ir
    filter_upwards [wlim,ae_clock] with u w hu
    have vv := r102_ring_cov_monotone hg hb mark.1 mark.2 hx hu.1
    have vl : V (x,u.1) ≤ a u.1 := vv.trans_eq (base _ hx hu.1)
    have ur : U (u.2,z)=b u.2 := base _ hu.2 hz
    change V (x,u.1)*W u*U (u.2,z) ≤ a u.1*η*b u.2
    rw [ur]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right vl (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left w (cn _)))
      (cn _)
  filter_upwards [dU,yV,ae_clock] with y a b hy
  have q := r102_ordinary_mixed_closed_circle hg hb 0 D S hF symm hy.1 hy.2
  rw [r102_ring_zero_bias_connected hg hb _ hy.1 hy.2,
    r102_mark_field_identification_one,r102_mark_field_identification] at q
  have eI : (∫ v, V (y.1,v.1)*W v*
      r102RingConnected Γ β 0 (ringField β 1 D) (v.2,y.2) ∂clock2) =
        ∫ v, V (y.1,v.1)*W v*U (v.2,y.2) ∂clock2 := by
    apply integral_congr_ae
    filter_upwards [ae_clock] with v hv
    rw [r102_ring_zero_bias_connected hg hb _ (y:=(v.2,y.2)) hv.2 hy.2]
  change U y-V y ≤ β^2*(∫ v, V (y.1,v.1)*W v*
    r102RingConnected Γ β 0 (ringField β 1 D) (v.2,y.2) ∂clock2) at q
  rw [eI] at q
  rw [a,b]
  refine q.trans ((mul_le_mul_of_nonneg_left (xi y.1 y.2 hy.1 hy.2) (sq_nonneg β)).trans ?_)
  let A := fun j : ℝ => r102CircleDyad β c (y.1,j)
  let B := fun j : ℝ => r102CircleDyad β c (j,y.2)
  have e (u : ℝ × ℝ) :
      r102CircleDyad β c (y.1,u.1)*η*r102CircleDyad β c (u.2,y.2) = η*(A u.1*B u.2) := by
    simp only [A,B]; ring
  simp_rw [e]
  rw [integral_const_mul,integral_prod_mul A B]
  have am : β*(∫ u, A u ∂clock) ≤ χ := (r102_circle_row_mass hb pc y.1).trans_le mass
  have bm : β*(∫ u, B u ∂clock) ≤ χ := (r102_circle_col_mass hb pc y.2).trans_le mass
  have bn : 0 ≤ β*(∫ u, B u ∂clock) := mul_nonneg hb.le (integral_nonneg fun _ => cn _)
  have p := mul_le_mul am bm bn hχ0
  change β^2*(η*((∫ u, A u ∂clock)*(∫ u, B u ∂clock)))≤χ^2*η
  calc
    _ = η*((β*(∫ u, A u ∂clock))*(β*(∫ u, B u ∂clock))) := by ring
    _ ≤ η*(χ*χ) := mul_le_mul_of_nonneg_left p hη
    _ = _ := by ring

end SK
end
end
#print axioms SK.r102_ring_cov_symmetric
#print axioms SK.r102_canonical_ordered_mark
#print axioms SK.r102_positive_contrast_symmetric
#print axioms SK.r102_ae_ordered_step
