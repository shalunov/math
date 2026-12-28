import IU1077SideSeparation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

theorem short_rectangle {a s b u v r : G} (hs : s ∈ P.R a) (z : P.d a s r ≤ 24*P.e)
    {B : ℕ} (e₁ : P.d a 1 b ≤ B + P.e) (e₂ : P.d a u v ≤ B + P.e)
    (one : P.d a b u ≤ P.e ∨ P.d a r v ≤ P.e)
    (m : P.d a b u ≤ P.d a (s*b) u + P.e)
    (n : P.d a v r ≤ P.d a (s*v) r + P.e) :
    P.d a 1 r ≤ 4*B + 31*P.e := by
  have l₁ := P.tri a 1 b r
  have l₂ := P.tri a b u r
  have l₃ := P.tri a u v r
  rcases one with lo|lo
  · have w₁ := P.tri a (s*v) s r
    have w₂ := P.turn hs v 1
    rw [mul_one,P.sym a v 1] at w₂
    have w₃ := P.tri a 1 b v
    have w₄ := P.tri a b u v
    omega
  · have w₁ := P.tri a (s*b) s u
    have w₂ := P.turn hs b 1
    rw [mul_one,P.sym a b 1] at w₂
    have w₃ := P.tri a s r u
    rw [P.sym a r u] at w₃
    rw [P.sym a r v] at lo
    omega

end
end IU1077.Spin
