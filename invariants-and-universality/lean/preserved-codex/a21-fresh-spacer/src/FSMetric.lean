import FSMatch

/-! The finite normalized matching distance. Two empty words have distance
zero, and a single empty word paired with a nonempty one has distance one. -/
noncomputable section
namespace ToralAbC.Symbolic.Spacer

variable {α : Type} {u v x y : List α}

def fbar (u v : List α) : ℝ :=
  if u.length + v.length = 0 then 0 else
    1 - 2 * (best u v : ℝ) / ↑(u.length + v.length)

theorem both_empty : fbar ([] : List α) [] = 0 := by simp [fbar]

theorem one_empty (h : u.length + v.length ≠ 0) (he : u = [] ∨ v = []) :
    fbar u v = 1 := by
  obtain ⟨M⟩ := attained u v
  have hb := size_bounds M
  have hz : best u v = 0 := by
    rcases he with rfl | rfl <;> simp at hb <;> omega
  rw [fbar, ite_eq_right h, hz]
  norm_num

theorem fbar_eq (h : 0 < u.length + v.length) :
    fbar u v = 1 - 2 * (best u v : ℝ) / ↑(u.length + v.length) :=
  ite_eq_right h.ne'

theorem fbar_nonneg (u v : List α) : 0 ≤ fbar u v := by
  obtain ⟨M⟩ := attained u v
  have hb := size_bounds M
  by_cases h : u.length + v.length = 0
  · simp [fbar, h]
  rw [fbar_eq (Nat.pos_of_ne_zero h), sub_nonneg, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (show 2 * best u v ≤ u.length + v.length by omega)

/-- General positional deletion estimate. The zero-denominator cases use the
empty conventions, so even a crop consisting entirely of spacers is allowed. -/
theorem deletion_bound (hx : x.Sublist u) (hy : y.Sublist v) {eu ev : ℕ}
    (hu : u.length - x.length ≤ eu) (hv : v.length - y.length ≤ ev) :
    fbar x y - 2 * (↑(eu + ev) : ℝ) / ↑(u.length + v.length) ≤ fbar u v := by
  by_cases h : x.length + y.length = 0
  · rw [fbar, ite_eq_left h]
    exact (sub_nonpos.mpr (by positivity)).trans (fbar_nonneg _ _)
  have hp := Nat.pos_of_ne_zero h
  have hl := Nat.add_le_add hx.length_le hy.length_le
  have hd : (↑(x.length + y.length) : ℝ) ≤ ↑(u.length + v.length) := by exact_mod_cast hl
  have hc : (0 : ℝ) < ↑(x.length + y.length) := by exact_mod_cast hp
  have hb : (best u v : ℝ) ≤ (best x y : ℝ) + ↑(eu + ev) := by
    exact_mod_cast (best_loss hx hy).trans (Nat.add_le_add_left (Nat.add_le_add hu hv) _)
  rw [fbar_eq hp, fbar_eq (hp.trans_le hl)]
  have hf : 2 * (best u v : ℝ) / ↑(u.length + v.length) ≤
      2 * (best x y : ℝ) / ↑(x.length + y.length) +
      2 * (↑(eu + ev) : ℝ) / ↑(u.length + v.length) := by
    calc
      _ ≤ 2 * ((best x y : ℝ) + ↑(eu + ev)) / ↑(u.length + v.length) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)
      _ = 2 * (best x y : ℝ) / ↑(u.length + v.length) +
          2 * (↑(eu + ev) : ℝ) / ↑(u.length + v.length) := by rw [mul_add, add_div]
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (by positivity) hc hd) le_rfl
  linarith

theorem exact_deletions (hx : x.Sublist u) (hy : y.Sublist v) :
    fbar x y - 2 * (↑((u.length - x.length) + (v.length - y.length)) : ℝ) /
      ↑(u.length + v.length) ≤ fbar u v :=
  deletion_bound hx hy le_rfl le_rfl

/-- Ratio form of the general loss estimate, including unequal lengths. -/
theorem deletion_ratio (hx : x.Sublist u) (hy : y.Sublist v) {eu ev : ℕ}
    (hu : u.length - x.length ≤ eu) (hv : v.length - y.length ≤ ev)
    {r : ℝ} (hr : 0 < r) (hn : 0 < u.length + v.length)
    (h : r * ↑(eu + ev) ≤ ↑(u.length + v.length)) :
    fbar x y - 2 / r ≤ fbar u v := by
  have hd : (0 : ℝ) < ↑(u.length + v.length) := by exact_mod_cast hn
  refine le_trans (sub_le_sub_left ?_ _) (deletion_bound hx hy hu hv)
  rw [div_le_div_iff₀ hd hr]
  linarith

end ToralAbC.Symbolic.Spacer
