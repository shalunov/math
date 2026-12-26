import HostCategory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
## A uniform power estimate

Normalize the vector of each small nonidentity element by its length. A finite
net of these bounded vectors supplies representatives with a common positive
lower bound on their lengths. A suitable integer power approximately matches
both the direction and the scale of one of these representatives.
-/
namespace IU17101

namespace PowerTest

open Filter Topology

/-- At sufficiently small scales there is a representative of nearby direction
whose length is much larger but still below δ. The proof also covers an empty net. -/
theorem nearby {Q E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : Q → E) (p : Q → ℝ) (B δ : ℝ)
    (hu : ∀ z, 0 < p z → ‖u z‖ ≤ B) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, 0 < p z → p z < r →
      ∃ w, 0 < p w ∧ p w < δ ∧ r < δ * p w ∧ ‖u z - u w‖ < δ := by
  let S := {z | 0 < p z ∧ p z < δ}
  have ht : TotallyBounded (u '' S) := by
    apply (isCompact_closedBall (0 : E) B).totallyBounded.subset
    rintro _ ⟨z, hz, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu z hz.1
  obtain ⟨T, hT, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded ht δ hδ
  obtain ⟨W, hW, hwfin, rfl⟩ := hfin.exists_subset_finite_image_eq hT
  have hall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ W, r < δ * p w :=
    hwfin.eventually_all.mpr fun w hw => eventually_lt_nhds (mul_pos hδ (hW hw).1)
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hrpos, hrδ, hrW⟩ := (hr.and (eventually_nhdsWithin_of_eventually_nhds
    ((eventually_lt_nhds hδ).and hall))).exists
  refine ⟨r, hrpos, ?_⟩
  intro z hz hzr
  have hzS : z ∈ S := ⟨hz, hzr.trans hrδ⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hzw⟩ := Set.mem_iUnion₂.mp (hcover ⟨z, hzS, rfl⟩)
  refine ⟨w, (hW hw).1, (hW hw).2, hrW w hw, ?_⟩
  simpa only [Metric.mem_ball, dist_eq_norm] using hzw

/-- Rounding the ratio down leaves an error smaller than one step. -/
theorem rounding {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) * s ≤ t ∧ t - (k : ℝ) * s ≤ s := by
  have h : 1 ≤ t / s := (one_le_div hs).mpr hst
  refine ⟨⌊t / s⌋₊, (Nat.one_le_floor_iff _).mpr h,
    (le_div_iff₀ hs).mp (Nat.floor_le (zero_le_one.trans h)), ?_⟩
  have hlt := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (t / s))
  linarith

/-- Error from the power estimate, changing direction, and rounding the scale. -/
theorem vector_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V x y : E} {s t B δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ δ)
    (hr : t - s ≤ δ * t) (hy : ‖y‖ ≤ B) (hxy : ‖x - y‖ ≤ δ)
    (hv : ‖V - s • x‖ ≤ (B * t) ^ 2) :
    ‖V - t • y‖ ≤ (B ^ 2 + 1 + B) * δ * t := by
  have ht0 := hs.trans hst
  have hδ0 := ht0.trans ht
  have hdir : ‖s • x - s • y‖ ≤ δ * t := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_comm δ]
    exact mul_le_mul hst hxy (norm_nonneg _) ht0
  have hscale : ‖s • y - t • y‖ ≤ δ * t * B := by
    rw [norm_sub_rev, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact mul_le_mul hr hy (norm_nonneg _) (mul_nonneg hδ0 ht0)
  have hquad : (B * t) ^ 2 ≤ B ^ 2 * δ * t := by
    rw [mul_pow, sq t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg B)) ht0
  calc
    ‖V - t • y‖ ≤ ‖V - s • x‖ + ‖s • x - t • y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B ^ 2 * δ * t + (δ * t + δ * t * B) :=
      add_le_add (hv.trans hquad)
        ((norm_sub_le_norm_sub_add_norm_sub _ (s • y) _).trans (add_le_add hdir hscale))
    _ = _ := by ring

end PowerTest

/-- With fixed finite-dimensional vector estimates, a uniform positive margin
is achievable by some positive power of each nonidentity element. -/
theorem power_test {Q E : Type} [Group Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : Q → E) (p : Q → ℝ) (hp : ∀ z, z ≠ 1 → 0 < p z)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hv : ∀ z, ‖v z‖ ≤ B * p z)
    (hl : ∀ z w, p w ≤ p z + A * ‖v z - v w‖)
    (hpow : ∀ (z : Q) (k : ℕ), ‖v (z ^ k) - (k : ℝ) • v z‖ ≤ ((k : ℝ) * ‖v z‖) ^ 2)
    (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ z : Q, z ≠ 1 → ∃ k : ℕ, 0 < k ∧
      (1 - η) * k * p z + a ≤ p (z ^ k) := by
  let θ := min η 1
  have hθ : 0 < θ := lt_min hη zero_lt_one
  have hθη : θ ≤ η := min_le_left _ _
  have hθ1 : θ ≤ 1 := min_le_right _ _
  let C := A * (B ^ 2 + 1 + B)
  have hC : 0 < C := by unfold C; positivity
  let δ := min 1 (θ / 2 / C)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hθ) hC)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC : C * δ ≤ θ / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  let u (z : Q) := (p z)⁻¹ • v z
  have hu (z : Q) (hz : 0 < p z) : ‖u z‖ ≤ B := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz)]
    exact (inv_mul_le_iff₀ hz).mpr ((hv z).trans_eq (mul_comm _ _))
  have hnorm (z : Q) (hz : 0 < p z) : p z • u z = v z :=
    smul_inv_smul₀ hz.ne' _
  obtain ⟨r, hr, hnet⟩ := PowerTest.nearby u p B δ hu hδ
  refine ⟨θ / 2 * r, mul_pos (half_pos hθ) hr, ?_⟩
  intro z hne
  have hz := hp z hne
  by_cases hzr : p z < r
  · obtain ⟨w, hw, hwδ, hrw, hzw⟩ := hnet z hz hzr
    have hrle : r ≤ p w :=
      hrw.le.trans (mul_le_of_le_one_left hw.le hδ1)
    obtain ⟨k, hk, hkz, hrem⟩ := PowerTest.rounding hz (hzr.le.trans hrle)
    refine ⟨k, hk, ?_⟩
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hstep := mul_nonneg hk0 hz.le
    have hvk : ‖v (z ^ k) - ((k : ℝ) * p z) • u z‖ ≤ (B * p w) ^ 2 := by
      rw [mul_smul, hnorm z hz]
      apply (hpow z k).trans
      apply (sq_le_sq₀ (mul_nonneg hk0 (norm_nonneg _)) (mul_nonneg hB.le hw.le)).mpr
      calc
        (k : ℝ) * ‖v z‖ ≤ k * (B * p z) := mul_le_mul_of_nonneg_left (hv z) hk0
        _ = B * (k * p z) := mul_left_comm _ _ _
        _ ≤ B * p w := mul_le_mul_of_nonneg_left hkz hB.le
    have hve := PowerTest.vector_error hstep hkz hwδ.le
      (hrem.trans (hzr.trans hrw).le) (hu w hw) hzw.le hvk
    rw [hnorm w hw] at hve
    have herr : A * ‖v (z ^ k) - v w‖ ≤ θ / 2 * p w := by
      apply (mul_le_mul_of_nonneg_left hve hA.le).trans
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hδC hw.le
    have hmain : (1 - η) * k * p z ≤ (1 - θ) * p w := by
      rw [mul_assoc]
      exact mul_le_mul (sub_le_sub_left hθη 1) hkz hstep (sub_nonneg.mpr hθ1)
    have hmargin := mul_le_mul_of_nonneg_left hrle (half_pos hθ).le
    linarith only [hl (z ^ k) w, herr, hmain, hmargin]
  · refine ⟨1, Nat.one_pos, ?_⟩
    rw [Nat.cast_one, mul_one, pow_one]
    have hmargin := mul_le_mul_of_nonneg_left (le_of_not_gt hzr) (half_pos hθ).le
    have heta := mul_le_mul_of_nonneg_right ((half_le_self hθ.le).trans hθη) hz.le
    linarith only [hmargin, heta]

end IU17101
