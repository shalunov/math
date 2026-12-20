module
public import SKR102AEOrderedRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β t χ : ℝ} {D Y : Kern}

/-- Transfer the verified scalar sup-error bootstrap to a contraction
bound without any assumption of a uniform kernel convergence rate. -/
theorem r102_ae_affine_contraction {f : (ℝ × ℝ) → ℝ} {q a : ℝ}
    (hq0 : 0 ≤ q) (hq : q < 1) (ha : 0 ≤ a) (h0 : ∀ᵐ u ∂clock2, f u ≤ 1)
    (step : ∀ δ, 0 ≤ δ → (∀ᵐ u ∂clock2, f u ≤ δ) → ∀ᵐ u ∂clock2, f u ≤ a+q*δ) :
    ∀ᵐ u ∂clock2, f u ≤ a/(1-q) := by
  let B := a/(1-q)
  have hd : 0 < 1-q := sub_pos.mpr hq
  have b0 : 0 ≤ B := div_nonneg ha hd.le
  have eq : B*(1-q)=a := div_mul_cancel₀ _ hd.ne'
  have seq (n : ℕ) : ∀ᵐ u ∂clock2, f u ≤ B+q^n := by
    induction n with
    | zero =>
      filter_upwards [h0] with u e
      simpa only [pow_zero] using e.trans (le_add_of_nonneg_left b0)
    | succ n ih =>
      have r := step (B+q^n) (add_nonneg b0 (pow_nonneg hq0 _)) ih
      have id : a+q*(B+q^n)=B+q^(n+1) := by rw [pow_succ]; nlinarith only [eq]
      rwa [id] at r
  have all : ∀ᵐ u ∂clock2, ∀ n, f u ≤ B+q^n := ae_all_iff.mpr seq
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_add B
  rw [add_zero] at lim
  exact all.mono (fun _ h => le_of_tendsto_of_tendsto' tendsto_const_nhds lim h)

/-- Full strict amplitude bound: a weaker actual ring fixed point
ordered below a true base local covariance has the R102 left rate, with
no assumption that the weaker point is translation invariant. -/
theorem r102_ordered_actual_kernel_rate (hg : 0 < Γ) (hb : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hχ0 : 0 ≤ χ) (hχ : χ < 1) {c : ℝ → ℝ} (hc : Measurable c) (pc : Function.Periodic c β)
    (cn : ∀ x, 0 ≤ c x) (cap : ∀ x, c x ≤ 1) (mass : (∫ v in 0..β, c v) ≤ χ)
    (base : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y = r102CircleDyad β c y)
    (Dfix : r102CanonicalRingMap Γ β 1 hg.le hb D=D)
    (Yfix : r102CanonicalRingMap Γ β t hg.le hb Y=Y)
    (hY : ∀ᵐ u ∂clock2, 0 ≤ Y u ∧ Y u ≤ D u) :
    ‖Y-D‖ ≤ (2*χ^2/(1-χ^2))*(1-t) := by
  let q := χ^2*t^2
  let a := χ^2*(1-t^2)
  let B := a/(1-q)
  have t2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
  have hq0 : 0≤q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have t0 : 0≤1-t := sub_nonneg.mpr ht1
  have hl : q≤χ^2 := mul_le_of_le_one_right (sq_nonneg _) t2
  have sχ : χ^2<1 := by simpa using pow_lt_pow_left₀ hχ hχ0 (by norm_num : 2≠0)
  have hq : q<1 := hl.trans_lt sχ
  have ha : 0≤a := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr t2)
  have b0 : 0≤B := div_nonneg ha (sub_nonneg.mpr hq.le)
  have dU : D=ᵐ[clock2] r102RingCov Γ β (ringField β 1 D) := by
    simpa only [Dfix] using r102_canonical_map_ae hg.le hb 1 D
  have h0 : ∀ᵐ u ∂clock2, D u-Y u ≤ 1 := by
    filter_upwards [dU,hY,ae_clock] with u a b hu
    exact (sub_le_self _ b.1).trans (a.trans_le ((base u hu.1 hu.2).trans_le (cap _)))
  have e : ∀ᵐ u ∂clock2, D u-Y u ≤ B := by
    apply r102_ae_affine_contraction hq0 hq ha h0
    intro δ hδ d
    have r := r102_ae_ordered_step hg hb ht0 ht1 hχ0 hc pc cn cap mass base Dfix Yfix hY hδ d
    exact r.mono (fun u b => b.trans_eq (by unfold a q; ring))
  have ne : ∀ᵐ u ∂clock2, ‖(D-Y) u‖≤B := by
    filter_upwards [Lp.coeFn_sub D Y,e,hY] with u h b hy
    change (D-Y) u=D u-Y u at h
    rw [h,Real.norm_of_nonneg (sub_nonneg.mpr hy.2)]
    exact b
  have m := Lp.norm_le_of_ae_bound b0 ne
  have hM : measureUnivNNReal clock2=1 := by simp [measureUnivNNReal]
  have qnorm : ‖D-Y‖≤B := by simpa only [hM,NNReal.coe_one,Real.one_rpow,one_mul] using m
  rw [norm_sub_rev]
  refine qnorm.trans ?_
  have hs : 0<1-χ^2 := sub_pos.mpr sχ
  have den : 1-χ^2 ≤ 1-q := sub_le_sub_left hl _
  have num : a ≤ (2*χ^2)*(1-t) := by
    unfold a
    nlinarith [mul_nonneg (sq_nonneg χ) (sq_nonneg (1-t))]
  calc
    B ≤ a/(1-χ^2) := div_le_div_of_nonneg_left ha hs den
    _ ≤ ((2*χ^2)*(1-t))/(1-χ^2) := div_le_div_of_nonneg_right num hs.le
    _ = (2*χ^2/(1-χ^2))*(1-t) := by ring

/-- Only actual optimizer membership and ordered covariance fixed-point
status remain, without a stationarity condition on the smaller point. -/
def R102LeftActualKernelRealization (Γ β : ℝ) (hg : 0 < Γ) (hb : 0 < β) (D : Kern) : Prop :=
  ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t,
    (∀ᵐ u ∂clock2, 0 ≤ Y u ∧ Y u ≤ D u) ∧ r102CanonicalRingMap Γ β t hg.le hb Y=Y

theorem r102_left_quadratic_of_actual_ordered_kernel (hg : 0 < Γ) (hb : 0 < β)
    (hχ0 : 0 ≤ χ) (hχ : χ < 1) {c : ℝ → ℝ} (hc : Measurable c) (pc : Function.Periodic c β)
    (cn : ∀ x, 0 ≤ c x) (cap : ∀ x, c x ≤ 1) (mass : (∫ v in 0..β, c v) ≤ χ)
    (base : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y = r102CircleDyad β c y)
    (Dfix : r102CanonicalRingMap Γ β 1 hg.le hb D=D)
    (recovered : R102LeftActualKernelRealization Γ β hg hb D) :
    ActualLeftFieldQuadratic Γ β D := by
  have hp : ∀ᶠ s in 𝓝[<] (1:ℝ), 0 < s := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  apply actual_left_field_quadratic_of_lipschitz (M:=2*χ^2/(1-χ^2))
  refine (recovered.and_eventually (hp.and eventually_mem_nhdsWithin)).mono ?_
  rintro s ⟨⟨Y,y,ho,fy⟩,hs0,hs1⟩
  change s<1 at hs1
  refine ⟨Y,y,?_⟩
  rw [abs_of_neg (sub_neg.mpr hs1),neg_sub]
  exact r102_ordered_actual_kernel_rate hg hb hs0.le hs1.le hχ0 hχ hc pc cn cap mass base Dfix fy ho

end SK
end
end
#print axioms SK.r102_ae_affine_contraction
#print axioms SK.r102_ordered_actual_kernel_rate
#print axioms SK.r102_left_quadratic_of_actual_ordered_kernel
