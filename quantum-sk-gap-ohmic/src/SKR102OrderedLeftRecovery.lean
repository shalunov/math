module
public import SKRight17
public import SKOptimalLeftModulus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set intervalIntegral
open scoped RealInnerProductSpace
namespace SK

variable {Γ β χ t : ℝ} {D Y : Kern}

/-- The exact normalized form of the ordered zero-bias current
comparison in R102 Ch.6 (35), specialized to J=c and L=t²k.
The two ordinary time measures account for the factor β² here. -/
def R102OrderedCircleComparison (β t : ℝ) (c k : ℝ → ℝ) : Prop :=
  ∀ z : ℝ × ℝ, r102CircleDyad β c z-r102CircleDyad β k z ≤
    β^2 * ∫ v, r102CircleDyad β k (z.1,v.1) *
      (r102CircleDyad β c v-t^2*r102CircleDyad β k v) *
      r102CircleDyad β c (v.2,z.2) ∂clock2

theorem r102_current_sandwich_bound (hb : 0 < β) (hχ0 : 0 ≤ χ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {c k : ℝ → ℝ} (hc : Measurable c) (hk : Measurable k) (per : Function.Periodic c β)
    (nonneg : ∀ x, 0 ≤ k x) (order : ∀ x, k x ≤ c x) (cap : ∀ x, c x ≤ 1)
    (mass : (∫ v in 0..β, c v) ≤ χ)
    {d : ℝ} (hd : 0 ≤ d) (supd : ∀ x, c x-k x ≤ d) (z : ℝ × ℝ) :
    β^2 * (∫ v, r102CircleDyad β k (z.1,v.1) *
      (r102CircleDyad β c v-t^2*r102CircleDyad β k v) *
      r102CircleDyad β c (v.2,z.2) ∂clock2) ≤ χ^2*((1-t^2)+t^2*d) := by
  let L := fun x : ℝ => r102CircleDyad β k (z.1,x)
  let R := fun x : ℝ => r102CircleDyad β c (x,z.2)
  let Q := fun v : ℝ × ℝ => r102CircleDyad β c v-t^2*r102CircleDyad β k v
  let B := (1-t^2)+t^2*d
  have ht : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
  have hB : 0 ≤ B := add_nonneg (sub_nonneg.mpr ht) (mul_nonneg (sq_nonneg t) hd)
  have hl (x) : 0 ≤ L x ∧ L x ≤ 1 := ⟨nonneg _,(order _).trans (cap _)⟩
  have hr (x) : 0 ≤ R x ∧ R x ≤ 1 := ⟨(nonneg _).trans (order _),cap _⟩
  have hq (v) : 0 ≤ Q v ∧ Q v ≤ 1 ∧ Q v ≤ B := by
    unfold Q r102CircleDyad B
    have v₁ := nonneg (β*(v.1-v.2))
    have v₂ := order (β*(v.1-v.2))
    have v₃ := cap (β*(v.1-v.2))
    have v₄ := supd (β*(v.1-v.2))
    have h₁ := (mul_le_of_le_one_left v₁ ht).trans v₂
    have h₂ := mul_nonneg (sq_nonneg t) v₁
    have h₃ := mul_le_mul_of_nonneg_left v₃ (sub_nonneg.mpr ht)
    have h₄ := mul_le_mul_of_nonneg_left v₄ (sq_nonneg t)
    exact ⟨sub_nonneg.mpr h₁,by linarith,by linarith⟩
  have lm : Measurable L := by
    unfold L r102CircleDyad
    exact hk.comp (measurable_const.mul (measurable_const.sub measurable_id))
  have rm : Measurable R := by
    unfold R r102CircleDyad
    exact hc.comp (measurable_const.mul (measurable_id.sub measurable_const))
  have qm : Measurable Q :=
    (r102_circle_dyad_meas hc).sub (measurable_const.mul (r102_circle_dyad_meas hk))
  have li : Integrable L clock := Integrable.of_bound lm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hl x).1]; exact (hl x).2)
  let S := fun x : ℝ => r102CircleDyad β c (z.1,x)
  have sm : Measurable S := by
    unfold S r102CircleDyad
    exact hc.comp (measurable_const.mul (measurable_const.sub measurable_id))
  have si : Integrable S clock := Integrable.of_bound sm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      change ‖c (β*(z.1-x))‖ ≤ 1
      rw [Real.norm_of_nonneg ((nonneg _).trans (order _))]
      exact cap _)
  have lmass : β*(∫ x, L x ∂clock) ≤ χ :=
    (mul_le_mul_of_nonneg_left (integral_mono li si (fun _ => order _)) hb.le).trans
      ((r102_circle_row_mass hb per z.1).le.trans mass)
  have rmass : β*(∫ x, R x ∂clock) ≤ χ := (r102_circle_col_mass hb per z.2).le.trans mass
  have i : Integrable (fun v : ℝ×ℝ => L v.1*Q v*R v.2) clock2 := by
    apply Integrable.of_bound (((lm.comp measurable_fst).mul qm).mul
      (rm.comp measurable_snd)).aestronglyMeasurable 1
    filter_upwards with v
    have n := mul_nonneg (hl v.1).1 (hq v).1
    change ‖L v.1*Q v*R v.2‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg n (hr v.2).1)]
    exact (mul_le_of_le_one_right n (hr v.2).2).trans
      ((mul_le_of_le_one_right (hl v.1).1 (hq v).2.1).trans (hl v.1).2)
  have j : Integrable (fun v : ℝ×ℝ => B*(L v.1*R v.2)) clock2 := by
    apply Integrable.of_bound (measurable_const.mul ((lm.comp measurable_fst).mul
      (rm.comp measurable_snd))).aestronglyMeasurable B
    filter_upwards with v
    have h := mul_nonneg (hl v.1).1 (hr v.2).1
    change ‖B*(L v.1*R v.2)‖ ≤ B
    rw [Real.norm_of_nonneg (mul_nonneg hB h)]
    exact mul_le_of_le_one_right hB ((mul_le_of_le_one_right (hl v.1).1 (hr v.2).2).trans (hl v.1).2)
  have q := integral_mono i j fun v =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq v).2.2 (hl v.1).1)
      (hr v.2).1).trans_eq (by ring)
  rw [MeasureTheory.integral_const_mul,integral_prod_mul L R] at q
  have upper := mul_le_mul lmass rmass
    (mul_nonneg hb.le (integral_nonneg fun x => (hr x).1)) hχ0
  change β^2*(∫ v, L v.1*Q v*R v.2 ∂clock2) ≤ χ^2*B
  calc
    _ ≤ β^2*(B*((∫ x, L x ∂clock)*(∫ x, R x ∂clock))) :=
      mul_le_mul_of_nonneg_left q (sq_nonneg β)
    _ = B*((β*(∫ x, L x ∂clock))*(β*(∫ x, R x ∂clock))) := by ring
    _ ≤ B*(χ*χ) := mul_le_mul_of_nonneg_left upper hB
    _ = _ := by ring

/-- R102 Ch.6 (209): a strict β-circle current bound pays for the
entire canonical left continuation. The constant is physical, not
scaled by an extra β, since clock2 has mass one. -/
theorem r102_ordered_circle_left_rate (hb : 0 < β) (hχ0 : 0 ≤ χ) (hχ : χ < 1)
    (ht0 : 0 < t) (ht1 : t < 1)
    {c k : ℝ → ℝ} (hc : Measurable c) (hk : Measurable k) (per : Function.Periodic c β)
    (nonneg : ∀ x, 0 ≤ k x) (order : ∀ x, k x ≤ c x) (cap : ∀ x, c x ≤ 1)
    (mass : (∫ v in 0..β, c v) ≤ χ)
    (current : R102OrderedCircleComparison β t c k)
    (hD : r102CircleDyad β c =ᵐ[clock2] D) (hY : r102CircleDyad β k =ᵐ[clock2] Y) :
    ‖Y-D‖ ≤ (2*χ^2/(1-χ^2))*(1-t) := by
  let d := ⨆ x : ℝ, c x-k x
  have capd : BddAbove (Set.range (fun x : ℝ => c x-k x)) :=
    ⟨1,by rintro _ ⟨x,rfl⟩; exact (sub_le_self _ (nonneg x)).trans (cap x)⟩
  have supd (x : ℝ) : c x-k x ≤ d := le_ciSup capd x
  have hd : 0 ≤ d := (sub_nonneg.mpr (order 0)).trans (supd 0)
  have q : d ≤ χ^2*((1-t^2)+t^2*d) := by
    apply ciSup_le
    intro x
    have p := current (x/β,0)
    have v : β*(x/β-0)=x := by rw [sub_zero,← mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
    simp only [r102CircleDyad,v] at p
    exact p.trans (r102_current_sandwich_bound hb hχ0 ht0.le ht1.le hc hk per
      nonneg order cap mass hd supd (x/β,0))
  have hgap : 0 < 1-χ^2 := by
    nlinarith [mul_pos (sub_pos.mpr hχ) (by linarith : 0<1+χ)]
  have b : t^2*d ≤ d := by
    apply mul_le_of_le_one_left hd
    simpa using pow_le_pow_left₀ ht0.le ht1.le 2
  have a : (1-χ^2)*d ≤ χ^2*(1-t^2) := by
    nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg χ)]
  have f : χ^2*(1-t^2) ≤ (2*χ^2)*(1-t) := by
    have p := mul_le_mul_of_nonneg_right (show 1+t≤2 by linarith) (sub_nonneg.mpr ht1.le)
    nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg χ)]
  have hz : d ≤ (2*χ^2/(1-χ^2))*(1-t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hgap]
    exact a.trans f
  refine le_trans ?_ hz
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) hd
  have dc : (∫ _ : ℝ×ℝ, d^2 ∂clock2) = d^2 := by simp
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← dc]
  apply integral_mono_ae (L2.integrable_inner (𝕜:=ℝ) (Y-D) (Y-D)) (integrable_const _)
  filter_upwards [Lp.coeFn_sub Y D,hD,hY] with x hx xD xY
  rw [Real.inner_apply,hx]
  change (Y x-D x)*(Y x-D x) ≤ d^2
  rw [xD.symm,xY.symm,← sq,← sq_abs]
  change |k (β*(x.1-x.2))-c (β*(x.1-x.2))|^2 ≤ d^2
  rw [abs_of_nonpos (sub_nonpos.mpr (order _)),neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (order _)) (supd _) 2

/-- A pressure recovery gate, not a fixed-point axiom: the ordered
branches must be realized by genuine rescaled pressure optimizers.
The same strict covariance c represents D at base amplitude one. -/
def R102RecoveredSmallerAmplitude (Γ β : ℝ) (c : ℝ → ℝ) : Prop :=
  ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ (Y : Kern) (k : ℝ → ℝ),
    Y ∈ ampCenters Γ β t ∧ Measurable k ∧ (∀ x, 0 ≤ k x) ∧ (∀ x, k x ≤ c x) ∧
    R102OrderedCircleComparison β t c k ∧ r102CircleDyad β k =ᵐ[clock2] Y

theorem actual_left_field_quadratic_of_r102_recovery (hb : 0 < β)
    (hχ0 : 0 ≤ χ) (hχ : χ < 1)
    {c : ℝ → ℝ} (hc : Measurable c) (per : Function.Periodic c β)
    (cap : ∀ x, c x ≤ 1) (mass : (∫ v in 0..β, c v) ≤ χ)
    (hD : r102CircleDyad β c =ᵐ[clock2] D)
    (h : R102RecoveredSmallerAmplitude Γ β c) : ActualLeftFieldQuadratic Γ β D := by
  have hp : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  apply actual_left_field_quadratic_of_lipschitz (M:=2*χ^2/(1-χ^2))
  refine (h.and_eventually (hp.and eventually_mem_nhdsWithin)).mono ?_
  rintro t ⟨⟨Y,k,y,hk,hn,ho,hi,hY⟩,ht0,ht1⟩
  change t<1 at ht1
  refine ⟨Y,y,?_⟩
  rw [abs_of_neg (sub_neg.mpr ht1),neg_sub]
  exact r102_ordered_circle_left_rate hb hχ0 hχ ht0 ht1 hc hk per hn ho cap mass hi hD hY

end SK
end
end
