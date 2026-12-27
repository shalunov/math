import IUStripes

/-! An all-stage, tree-dependent strongly uniform Feldman construction.
This establishes the numerical, readability and distribution layer.
No inverse-conjugacy assertion is made for this rule. -/
noncomputable section
open Function Equiv Filter Topology
namespace ToralAbC.Symbolic

namespace Rows
open Feldman
abbrev Tags (n s : ℕ) := Word Bits (n+1) × Fin (s*2)
def count (n s : ℕ) := Fintype.card (Tags n s)
def tag {n s : ℕ} (w : Word Bits (n+1)) (j : Fin (s*2)) : Fin (count n s) :=
  Fintype.equivFin (Tags n s) (w,j)

variable (n : ℕ) (a : Angle) (s : Pos)

def C : Pos := ⟨span s.val (count n s.val * Twist.blocks n a.q) 1,
  Nat.mul_pos (pow_pos s.property _) one_pos⟩

theorem C_mult : s.val^2 ∣ (C n a s).val := by
  unfold C span digits
  dsimp only
  rw [mul_one]
  exact pow_dvd_pow _ (by omega)

theorem blocks_ge : 4 ≤ Twist.blocks n a.q := by
  have he := Nat.le_mul_of_pos_right (2^(n+2)) a.pos
  exact le_trans (by rw [pow_add]; have ht : 0 < (2:ℕ)^n := by positivity
                     omega) he

def prevEll : List (Pos × Pos × Pos) → ℕ
  | [] => 1
  | (_,l,_)::_ => l.val

def nextWords (past : List (Pos × Pos × Pos)) : Words Bits n a s where
  c := C n a s
  mult := C_mult n a s
  ratio := ⟨2,by decide⟩
  even := ⟨s.val,by simp only [mul_two]⟩
  lower := 9*(prevEll past)^2 + 2
  divisor := ⟨1,by decide⟩
  letters w z := pre (tag (s := s.val) w z.2) z.1
  uniform w := by
    intro j t
    have ht := pre_flat (D := Twist.blocks n a.q) (s := s.val) (T := 1) (tag (s := s.val) w j) t
    rw [Fintype.card_fin,Fintype.card_fin] at ht
    exact (Nat.eq_div_of_mul_eq_left s.property.ne' ht)


end Rows
end ToralAbC.Symbolic
