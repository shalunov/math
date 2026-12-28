import IU1077ForceReduction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)
variable {t : G} {M : ℕ} (h : P.Launch t M)

theorem spin_left (a b g : G) : P.R (g*a) = P.R (g*b) ↔ P.R a = P.R b := by
  constructor
  · intro e
    have h := congrArg (fun H => Subgroup.map (MulAut.conj g⁻¹).toMonoidHom H) e
    rw [← P.move,← P.move,inv_mul_cancel_left,inv_mul_cancel_left] at h
    exact h
  intro e
  rw [P.move,P.move,e]

include h
theorem return_launch (n : ℕ) : P.d 1 (t⁻¹^n) 1 ≤ 3*M := by
  induction n with
  | zero => rw [pow_zero,P.zero]; omega
  | succ n ih => rw [pow_succ']; exact P.reverse_start h ih

theorem flight_off (i : ℕ) (x a : G) (hx : P.d 1 x 1 ≤ 3*M)
    (ha : P.d a x 1 ≤ 3*M) (off : ∀ j : ℕ, P.R (t^j) ≠ P.R a) :
    P.d a x (t^i) ≤ 4*M := by
  induction i generalizing x a with
  | zero => rw [pow_zero]; omega
  | succ i ih =>
    have same := off 0
    rw [pow_zero] at same
    have u := (P.at_launch h i).2
    have := h.size
    by_cases n : P.d a (t^(i+1)) 1 ≤ P.e
    · have p := P.tri a x 1 (t^(i+1))
      rw [P.sym a 1 (t^(i+1))] at p
      omega
    have d := P.apart (Ne.symm same) (t^(i+1)) (lt_of_not_ge n)
    have p := P.tri 1 1 x (t^(i+1))
    rw [P.sym 1 1 x] at p
    have q := P.tri 1 x a (t^(i+1))
    rw [P.sym 1 a (t^(i+1))] at q
    have := P.apart same x (by omega)
    have small : P.d (t⁻¹*a) (t⁻¹*x) 1 ≤ 3*M := by
      rw [← P.left t (t⁻¹*a),mul_inv_cancel_left,mul_inv_cancel_left,mul_one]
      have := h.other same
      have := P.tri a x 1 t
      omega
    have z := ih _ _ (P.reverse_start h hx) small (by
      intro j e
      have r := (P.spin_left _ _ t).mpr e
      rw [mul_inv_cancel_left,← pow_succ'] at r
      exact off _ r)
    rw [← P.left t (t⁻¹*a),mul_inv_cancel_left,mul_inv_cancel_left,← pow_succ'] at z
    exact z

theorem flight_label {a : G} {i j : ℕ} (long : 4*M < P.d a (t⁻¹^i) (t^j)) :
    ∃ k : ℤ, P.R (t^k) = P.R a := by
  rw [← P.left (t^i),inv_pow,mul_inv_cancel,← pow_add] at long
  by_contra! off
  refine long.not_ge (P.flight_off h _ 1 _ (by rw [P.zero]; omega)
    (by rw [P.zero]; omega) ?_)
  intro l e
  apply off ((l:ℤ)-i)
  apply (P.spin_left _ _ (t^i)).mp
  rw [← zpow_natCast,← zpow_add,add_sub_cancel,zpow_natCast,zpow_natCast]
  exact e

end
end IU1077.Spin
