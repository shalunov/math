import IU1077MarkOverlap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)

theorem sample_length {a : G} (reg : ¬ IsOfFinOrder a) (l : ℕ) :
    ∃ n : ℕ, l ≤ W.d 1 (a^n) ∧ W.d 1 (a^n) ≤ l + W.d 1 a := by
  have ex := W.escapes reg l
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => rw [pow_zero,W.d_zero.mpr rfl]; omega
  | succ k =>
    have t := Nat.find_min ex (show k < Nat.find ex by omega)
    rw [pow_succ]
    exact (W.length_mul _ _).trans (by omega)

end
end IU1077.Alphabet
