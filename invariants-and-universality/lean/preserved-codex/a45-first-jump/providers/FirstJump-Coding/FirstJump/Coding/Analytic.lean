import FirstJump.Coding.Hilbert

/-! Derive the sampling estimate from weak continuity and the original
majorant bounds. A norm-square estimate handles the infinite tail. -/
open Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace FirstJump.Coding
variable {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Data used from the majorant theorem after restriction to the selection. -/
structure Bounds (H : ℕ → X → Lp ℝ 2 μ) : Prop where
  weak : ∀ n, 1 ≤ n → ∀ z : Lp ℝ 2 μ, Continuous (fun x => ⟪H n x, z⟫_ℝ)
  unit : ∀ n, 1 ≤ n → ∀ x, ∀ᵐ p ∂μ, 0 ≤ H n x p ∧ H n x p ≤ 1
  small : ∀ n, 1 ≤ n → ∀ x, (∫ p, H n x p ∂μ) ≤ (1 / 2 : ℝ)^n

theorem mean_abs_le (g : Lp ℝ 2 μ) : (∫ p, |g p| ∂μ) ≤ ‖g‖ := by
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable g),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable g), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

omit [IsProbabilityMeasure μ] in
theorem avg_ae {j : ℕ} (f : Word j → Lp ℝ 2 μ) :
    ∀ᵐ p ∂μ, avg f p = avg (fun w => f w p) := by
  unfold avg
  filter_upwards [Lp.coeFn_smul (((2:ℝ)^j)⁻¹) (∑ w, f w),
    Lp.coeFn_finsetSum Finset.univ f] with p hp hs
  simp only [hp, Pi.smul_apply, hs, Finset.sum_apply]

theorem avg_sub_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : ℕ} (f : Word j → V) (c : V) :
    avg (fun w => f w - c) = avg f - c := by
  simp only [avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_word,
    smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (by positivity), one_smul]

namespace Bounds
variable {H : ℕ → X → Lp ℝ 2 μ} (h : Bounds H)
include h

theorem diff_sq {n : ℕ} (hn : 1 ≤ n) (x y : X) :
    ‖H n x - H n y‖ ^ 2 ≤ 2 * (1 / 2 : ℝ)^n := by
  let g := H n x - H n y
  have hx := (Lp.memLp (H n x)).integrable (by norm_num)
  have hy := (Lp.memLp (H n y)).integrable (by norm_num)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine (integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) g g) (hx.add hy) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub (H n x) (H n y), h.unit n hn x, h.unit n hn y]
      with p hg ux uy
    dsimp only [g]
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hg, Pi.sub_apply, Pi.add_apply]
    nlinarith [ux.1, ux.2, uy.1, uy.2, mul_nonneg ux.1 uy.1]
  · simp only [Pi.add_apply]
    rw [integral_add hx hy]
    linarith [h.small n hn x, h.small n hn y]

theorem diff_le {n : ℕ} (hn : 1 ≤ n) (x y : X) : ‖H n x - H n y‖ ≤ 1 := by
  have ht := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hn
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  exact (h.diff_sq hn x y).trans (by norm_num at ht ⊢; linarith)

theorem cross {δ : ℝ} (hd : 0 < δ) {v : ℕ → X} {x : X}
    (hv : Tendsto v atTop (𝓝 x)) (k : ℕ) :
    ∀ᶠ l in atTop, ∀ n ≥ 1, |⟪H n (v l) - H n x, H n (v k) - H n x⟫_ℝ| ≤ δ := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  obtain ⟨N, tail⟩ := eventually_atTop.1 (lim.eventually
    (ge_mem_nhds (show (0:ℝ) < δ^2 / 2 by positivity)))
  have small : ∀ᶠ l in atTop, ∀ n : Fin N, 1 ≤ n.val →
      |⟪H n.val (v l) - H n.val x, H n.val (v k) - H n.val x⟫_ℝ| ≤ δ := by
    apply eventually_all.mpr
    intro n
    by_cases hn : 1 ≤ n.val
    · let z := H n.val (v k) - H n.val x
      have hc := (h.weak n.val hn z).continuousAt.tendsto.comp hv
      have ht : Tendsto (fun l => |⟪H n.val (v l) - H n.val x, z⟫_ℝ|) atTop (𝓝 0) := by
        simp_rw [inner_sub_left]
        simpa only [Function.comp_def, sub_self, abs_zero] using
          (hc.sub (tendsto_const_nhds (x := ⟪H n.val x, z⟫_ℝ))).abs
      exact (ht.eventually (ge_mem_nhds hd)).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ hn' => (hn hn').elim
  filter_upwards [small] with l hl n hn
  by_cases lt : n < N
  · exact hl ⟨n, lt⟩ hn
  · rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    have hu : ‖H n (v l) - H n x‖ ≤ δ := by
      apply (sq_le_sq₀ (norm_nonneg _) hd.le).mp
      have ht : (1 / 2 : ℝ)^n ≤ δ^2 / 2 := tail n (le_of_not_gt lt)
      exact (h.diff_sq hn _ _).trans (by linarith)
    exact (mul_le_mul hu (h.diff_le hn _ _) (norm_nonneg _) hd.le).trans_eq (mul_one _)

theorem sample {I : Type*} [Finite I] (p : I → X) (v : I → ℕ → X)
    (hv : ∀ i, Tendsto (v i) atTop (𝓝 (p i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Block, ∀ i n, 1 ≤ n →
      ‖avg (fun w => H n (v i (B.pick w))) - H n (p i)‖ ≤ ε := by
  obtain ⟨B, hb⟩ := simultaneous (fun i n k => H n (v i k) - H n (p i))
    (fun _ _ hn _ => h.diff_le hn _ _) (fun _ hd i => h.cross hd (hv i)) hε
  refine ⟨B, fun i n hn => ?_⟩
  rw [← avg_sub_const]
  exact hb i n hn

end Bounds
end FirstJump.Coding
