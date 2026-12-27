import FSNames

/-! Local deficits. In the long case the alpha estimate bounds the
unmatched mass, not the matched mass. In a short cell the charge is at
most 7 L / (3 R), expressed without division. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

variable {a b t L R : ℕ} {α : ℝ}

theorem unbalanced (ha : t ≤ a) (hb : t ≤ b)
    (h : 4 * (a * R) ≤ 3 * (b * R) ∨ 4 * (b * R) ≤ 3 * (a * R)) (hr : 0 < R) :
    (↑(a + b) : ℝ) / 7 ≤ ↑(a + b) - 2 * (t : ℝ) := by
  have key : 14 * t ≤ 6 * (a + b) := by
    rcases h with h | h
    · rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h
      have := Nat.le_of_mul_le_mul_right h hr
      omega
    · rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h
      have := Nat.le_of_mul_le_mul_right h hr
      omega
  have h' : (14 : ℝ) * t ≤ 6 * ↑(a + b) := by exact_mod_cast key
  linarith

theorem short_cases (ha : t ≤ a) (hb : t ≤ b) (hr : 0 < R)
    (h : a * R < L ∨ b * R < L) :
    (↑(a + b) : ℝ) / 7 ≤ ↑(a + b) - 2 * (t : ℝ) ∨ 3 * R * (a + b) ≤ 7 * L := by
  rcases h with h | h
  · by_cases hu : 4 * L ≤ 3 * (b * R)
    · exact Or.inl (unbalanced ha hb (.inl (by omega)) hr)
    · right
      rw [Nat.mul_comm _ (a + b), ← Nat.mul_assoc, Nat.mul_comm (a + b) 3,
        Nat.mul_assoc, Nat.add_mul]
      omega
  · by_cases hu : 4 * L ≤ 3 * (a * R)
    · exact Or.inl (unbalanced ha hb (.inr (by omega)) hr)
    · right
      rw [Nat.mul_comm _ (a + b), ← Nat.mul_assoc, Nat.mul_comm (a + b) 3,
        Nat.mul_assoc, Nat.add_mul]
      omega

theorem long_deficit {B : Type} {u v : List B} (M : Match u v t)
    (hs : α ≤ fbar u v) (hp : 0 < u.length + v.length) :
    α * ↑(u.length + v.length) ≤ ↑(u.length + v.length) - 2 * (t : ℝ) := by
  have hpos : (0 : ℝ) < ↑(u.length + v.length) := by exact_mod_cast hp
  have hm : (t : ℝ) ≤ best u v := by exact_mod_cast le_best M
  rw [fbar_eq hp, le_sub_comm, div_le_iff₀ hpos] at hs
  linarith

theorem cell_charge (ha : t ≤ a) (hb : t ≤ b) (hr : 0 < R)
    (hα : 0 < α) (hα' : α < 1 / 7) (P : Prop)
    (long : ¬ P → L ≤ a * R → L ≤ b * R →
      α * ↑(a + b) ≤ ↑(a + b) - 2 * (t : ℝ)) :
    3 * (R : ℝ) * (2 * (t : ℝ)) ≤
    3 * R * (1 - α) * ↑(a + b) + 3 * R * (2 * α) * (↑(if P then t else 0) : ℝ) +
      7 * α * L := by
  have hn : 0 ≤ (↑(a + b) : ℝ) - 2 * (t : ℝ) := by
    rw [sub_nonneg]; exact_mod_cast (show 2 * t ≤ a + b by omega)
  have hc : 0 ≤ 7 * α * (L : ℝ) := by positivity
  have hd : (0 : ℝ) ≤ 3 * R := by positivity
  by_cases he : P
  · rw [ite_eq_left he]
    have hx := mul_nonneg (mul_nonneg hd (show 0 ≤ 1 - α by linarith)) hn
    linarith
  rw [ite_eq_right he, Nat.cast_zero]
  have good (h : α * ↑(a + b) ≤ ↑(a + b) - 2 * (t : ℝ)) :
      3 * (R : ℝ) * (2 * (t : ℝ)) ≤ 3 * R * (1 - α) * ↑(a + b) +
        3 * R * (2 * α) * 0 + 7 * α * L := by
    linarith [mul_le_mul_of_nonneg_left h hd]
  by_cases h : L ≤ a * R ∧ L ≤ b * R
  · exact good (long he h.1 h.2)
  rcases short_cases (L := L) ha hb hr (by omega) with huu | hs
  · exact good ((mul_le_mul_of_nonneg_right hα'.le
      (show (0 : ℝ) ≤ ↑(a + b) by positivity)).trans (by linarith))
  · have hs' : 3 * (R : ℝ) * ↑(a + b) ≤ 7 * (L : ℝ) := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_left hs' hα.le, mul_nonneg hd hn]
end ToralAbC.Symbolic.Replacement
