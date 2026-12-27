import BRDeficit

/-! Sum the cell bounds and pay for all unused positions from the
remaining nonnegative coefficient of the span length. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

variable {L R N K M : ℕ} {α : ℝ}

theorem total_charge {C : Type} [Fintype C]
    (weight span credit : C → ℕ) (hα : 0 < α) (hα' : α < 1 / 7)
    (mass : ∑ c, weight c = K)
    (space : ∑ c, span c ≤ N * L)
    (paid : ∑ c, credit c ≤ L * M)
    (count : Fintype.card C ≤ N)
    (localBound : ∀ c, 3 * (R : ℝ) * (2 * (weight c : ℝ)) ≤
      3 * R * (1 - α) * (span c : ℝ) + 3 * R * (2 * α) * (credit c : ℝ) + 7 * α * L) :
    3 * (R : ℝ) * (2 * (K : ℝ)) ≤
      3 * R * (1 - α) * ((N : ℝ) * L) + 3 * R * (2 * α) * ((L : ℝ) * M) +
        N * (7 * α * L) := by
  have h := sum_le_sum (s := univ) (fun c _ => localBound c)
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, mass, sum_const, card_univ,
    nsmul_eq_mul] at h
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast space)
      (mul_nonneg (by positivity) (by linarith))
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (by positivity)
  · push_cast
    have hc : (Fintype.card C : ℝ) ≤ N := by exact_mod_cast count
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 7 * α * L by positivity)]

/-- We retain slack: the short-cell charge costs at most 7α/(3R). -/
theorem normalize_charge (hN : 0 < N) (hL : 0 < L) (hR : 0 < R)
    (hα' : α < 1 / 7)
    (h : 3 * (R : ℝ) * (2 * (K : ℝ)) ≤
      3 * R * (1 - α) * ((N : ℝ) * L) + 3 * R * (2 * α) * ((L : ℝ) * M) +
        N * (7 * α * L)) :
    α * (1 - 2 * (M : ℝ) / N) - 1 / R < 1 - 2 * (K : ℝ) / ↑(N * L) := by
  have hx := mul_lt_mul_of_pos_right (show 7 * α < 3 by linarith)
    (show (0 : ℝ) < N * (L : ℝ) by positivity)
  rw [Nat.cast_mul]
  field_simp
  linarith
end ToralAbC.Symbolic.Replacement
