import IU1077PrimePower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

/-- A transverse move with a single large projection at the identity
axis. Its projections to every other axis are small. -/
structure Launch (t : G) (M : ℕ) : Prop where
  size : P.e ≤ M
  diff : P.R 1 ≠ P.R t
  jump : 10*M < P.d 1 1 t
  other : ∀ ⦃a⦄, P.R 1 ≠ P.R a → P.d a 1 t ≤ M
  base : ∀ ⦃a⦄, P.R 1 = P.R a → ∀ x y, P.d a x y = P.d 1 x y

variable {t : G} {M : ℕ} (h : P.Launch t M)

include h

theorem at_launch (i : ℕ) :
    P.d 1 (t^(i+1)) t ≤ M ∧ 9*M < P.d 1 1 (t^(i+1)) := by
  suffices s : P.d 1 (t^(i+1)) t ≤ M from
    ⟨s,by have := P.tri 1 1 (t^(i+1)) t; have := h.jump; omega⟩
  induction i with
  | zero => rw [pow_one,P.zero]; omega
  | succ i ih =>
    have k := P.left t 1 1 (t^(i+1))
    rw [mul_one,← pow_succ'] at k
    have z := P.tri 1 1 (t^(i+1)) t
    have := h.jump
    have u := P.tri t t 1 (t^(i+1+1))
    rw [P.sym t t 1,P.sym t 1 (t^(i+1+1))] at u
    have := h.other h.diff
    have := h.size
    exact (P.apart h.diff.symm (t^(i+1+1)) (by omega)).trans h.size

theorem reverse_start {x : G} (hx : P.d 1 x 1 ≤ 3*M) :
    P.d 1 (t⁻¹*x) 1 ≤ 3*M := by
  rw [← P.left t 1, mul_one,mul_inv_cancel_left]
  have := h.jump
  have := h.size
  have k := P.tri 1 1 x t
  rw [P.sym 1 1 x] at k
  have := P.apart h.diff x (by omega)
  have := h.other h.diff
  have := P.tri t x 1 t
  omega

/-- Bound all powers simultaneously, with no factor depending on i. -/
theorem flight (i : ℕ) (x a : G) (hx : P.d 1 x 1 ≤ 3*M) (ha : P.d a x 1 ≤ 3*M) :
    P.d a x (t^i) ≤ P.d 1 1 t + 4*M := by
  induction i generalizing x a with
  | zero => rw [pow_zero]; omega
  | succ i ih =>
    obtain ⟨s,u⟩ := P.at_launch h i
    have := h.size
    have := h.jump
    by_cases same : P.R 1 = P.R a
    · rw [h.base same]
      have p := P.tri 1 1 t (t^(i+1))
      rw [P.sym 1 t (t^(i+1))] at p
      have := P.tri 1 x 1 (t^(i+1))
      omega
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
    have z := ih _ _ (P.reverse_start h hx) small
    rw [← P.left t (t⁻¹*a),mul_inv_cancel_left,mul_inv_cancel_left,← pow_succ'] at z
    exact z

end
end IU1077.Spin
