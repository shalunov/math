import HostCategory
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Control a continuous vector coordinate by the given group metric. The
quadratic estimate is used at powers whose linear term lies in [1/4, 1/2).
-/

namespace IU17101

/-- Raise a small positive length to a prescribed scale by an integer multiple. -/
theorem exists_power_scale {t a : ℝ} (ht : 0 < t) (hta : t ≤ a) :
    ∃ k : ℕ, 0 < (k : ℝ) ∧ a ≤ (k : ℝ) * t ∧ (k : ℝ) * t < 2 * a := by
  have h : 0 < a / t := div_pos (ht.trans_le hta) ht
  refine ⟨⌈a / t⌉₊, Nat.cast_pos.mpr (Nat.ceil_pos.mpr h),
    (div_le_iff₀ ht).mp (Nat.le_ceil _), ?_⟩
  calc
    (⌈a / t⌉₊ : ℝ) * t < (a / t + 1) * t :=
      mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one h.le) ht
    _ = a + t := by rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul]
    _ ≤ 2 * a := by rw [two_mul]; exact add_le_add_right hta _

theorem dist_pow_one_le (Q : MG) (z : Q) (k : ℕ) :
    dist (z ^ k) 1 ≤ (k : ℝ) * dist z 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    calc
      dist (z ^ k * z) 1 ≤ dist (z ^ k * z) (1 * z) + dist (1 * z) 1 :=
        dist_triangle _ _ _
      _ ≤ (k : ℝ) * dist z 1 + dist z 1 := by
        rw [Q.eligible.right, one_mul]
        exact add_le_add_left ih _

/-- The power estimate and continuity force a global linear bound at the
identity, with no differentiability hypothesis on the given group metric. -/
theorem power_bound (Q : MG) [CompactSpace Q] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : Q → E) (hc : Continuous v) (h1 : v 1 = 0)
    (hpow : ∀ (z : Q) (k : ℕ),
      ‖v (z ^ k) - (k : ℝ) • v z‖ ≤ ((k : ℝ) * ‖v z‖) ^ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, ‖v z‖ ≤ B * dist z 1 := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨r, hr, hsmall⟩ := Metric.continuous_iff.mp hc 1 (1 / 8) (by norm_num)
  have hB : 0 < max 1 M / r := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hr
  refine ⟨max 1 M / r, hB, fun z => ?_⟩
  rcases (norm_nonneg (v z)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg hB.le dist_nonneg
  have step : ∃ k : ℕ, 0 < (k : ℝ) ∧ 1 / 8 ≤ ‖v (z ^ k)‖ ∧
      (k : ℝ) * ‖v z‖ ≤ max 1 M := by
    rcases le_or_gt ‖v z‖ (1 / 4) with hs | hs
    · obtain ⟨k, hk, hl, hu⟩ := exists_power_scale hz hs
      have hu' : (k : ℝ) * ‖v z‖ ≤ 1 / 2 := by linarith only [hu]
      refine ⟨k, hk, ?_, hu'.trans ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans (le_max_left _ _))⟩
      have hn := norm_sub_norm_le ((k : ℝ) • v z) (v (z ^ k))
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hk.le] at hn
      have hsquare := mul_le_mul_of_nonneg_left hu' (mul_nonneg hk.le hz.le)
      linarith only [hl, hn, hsquare, hpow z k]
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · rw [pow_one]
        linarith only [hs]
      · rw [Nat.cast_one, one_mul]
        exact (hM z (Set.mem_univ z)).trans (le_max_right _ _)
  obtain ⟨k, hk, hfar, hmax⟩ := step
  have hdist : r ≤ dist (z ^ k) 1 := by
    by_contra! h
    have hnear := hsmall (z ^ k) h
    rw [h1, dist_zero_right] at hnear
    exact hnear.not_ge hfar
  apply (mul_le_mul_iff_right₀ hk).mp
  calc
    (k : ℝ) * ‖v z‖ ≤ max 1 M := hmax
    _ = max 1 M / r * r := (div_mul_cancel₀ _ hr.ne').symm
    _ ≤ max 1 M / r * ((k : ℝ) * dist z 1) :=
      mul_le_mul_of_nonneg_left (hdist.trans (dist_pow_one_le Q z k)) hB.le
    _ = (k : ℝ) * (max 1 M / r * dist z 1) := mul_left_comm _ _ _

end IU17101
