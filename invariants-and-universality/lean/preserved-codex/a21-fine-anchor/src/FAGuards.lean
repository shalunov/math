import FARead

/-! Actual lower bounds on the number of fine cells and the crop sizes.
All rounding is handled in natural numbers before normalizing fbar. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

variable {m l T U H D L : ℕ}

theorem large_crops (hd : 4096 ≤ D)
    (hx : D*L*l ≤ T*16) (hy : D*L*l ≤ U*16) :
    512 * (l*L) ≤ T+U := by
  have h := Nat.mul_le_mul_right (l*L) hd
  rw [Nat.mul_comm l L, ← Nat.mul_assoc D] at h
  rw [Nat.mul_comm l L]
  omega

theorem quarter (hl : 11 ≤ l) (hL : 0 < L)
    (h : 512*(l*L) ≤ T+U)
    (hcost : 512*m ≤ 67*(T+U) + 128*l + 9*(l*L) + 512*(T/l + U/l + 4)) :
    4*m ≤ T+U := by
  have hx := (Nat.mul_le_mul_left (T/l) hl).trans (Nat.div_mul_le_self T l)
  have hy := (Nat.mul_le_mul_left (U/l) hl).trans (Nat.div_mul_le_self U l)
  have hw := Nat.le_mul_of_pos_right l hL
  omega

theorem half_distance (hh : 0 < H) (hm : 4*m ≤ H) :
    (1/2 : ℝ) ≤ 1 - 2*(m : ℝ)/H := by
  have h : 4*(m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

variable (e : Tolerances)

theorem count_min : 4096 ≤ N e := by
  have hd : 4 ≤ DepthOne.D e := Rows.blocks_ge 0 (angle e 0)
  have hh : (shape 0).H * (shape 0).H = 4 := rfl
  unfold N Expansion.count
  rw [hh]
  exact Nat.mul_le_mul hd (Nat.mul_le_mul_right 4 (period_ge e))

theorem fine_positive : 0 < Fine.L e :=
  Nat.mul_pos (pow_pos (by decide : 0 < (8 : ℕ)) _) (shape 0).scale_pos

theorem long_enough (hx : (angle e 1).q ≤ T*16) (hy : (angle e 1).q ≤ U*16) :
    512 * (ell e 0 * Fine.L e) ≤ T+U := by
  rw [length_formula] at hx hy
  exact large_crops (count_min e) hx hy
end ToralAbC.Symbolic.DepthOne.Fine
