import IU1077ShiftGaps
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

theorem polygon_cap {a b c d e l t r s : G} (hs : s ∈ P.R r)
    (close : P.d r (s*a) t ≤ 24*P.e)
    (op₁ : P.d r a b ≤ P.d r (s*a) b + P.e)
    (op₂ : P.d r c d ≤ P.d r (s*c) d + P.e)
    (op₃ : P.d r e l ≤ P.d r (s*e) l + P.e)
    (gap₁ : P.d r b c ≤ 7*P.e)
    (gap₂ : P.d r d e ≤ 7*P.e)
    (gap₃ : P.d r l t ≤ 7*P.e)
    (one : (P.d r c d ≤ 6*P.e ∧ P.d r e l ≤ 6*P.e) ∨
      (P.d r a b ≤ 6*P.e ∧ P.d r e l ≤ 6*P.e) ∨
      (P.d r a b ≤ 6*P.e ∧ P.d r c d ≤ 6*P.e)) :
    P.d r a t ≤ 91*P.e := by
  have aux (x y : G) (best : P.d r x y ≤ P.d r (s*x) y + P.e) :
      P.d r a t ≤ 2*(P.d r a x + P.d r y t) + 25*P.e := by
    have h₁ := P.tri r a x t
    have h₂ := P.tri r x y t
    have h₃ := P.tri r (s*x) (s*a) y
    have h₄ := P.tri r (s*a) t y
    rw [P.turn hs,P.sym r x a] at h₃
    rw [P.sym r t y] at h₄
    omega
  have h₁ := P.tri r a b c
  have h₂ := P.tri r c d e
  have h₃ := P.tri r a c e
  have h₄ := P.tri r d e t
  have h₅ := P.tri r e l t
  have h₆ := P.tri r b c t
  have h₇ := P.tri r c d t
  have h₈ := aux a b op₁
  have h₉ := aux c d op₂
  have h₁₀ := aux e l op₃
  rw [P.zero] at h₈
  omega

theorem cut_between (W : Alphabet G) (b : P.LocalBound W) (S : Set G) (hs : S ⊆ P.R 1)
    {x y : G} (m : x⁻¹*y ∈ normalClosure S) (ne : x ≠ y) :
    ∃ r s, s ∈ P.R r ∧ K < P.d r x y ∧ P.d r (s*x) y ≤ 24*P.e := by
  obtain ⟨r,s,k,l,t⟩ := P.cut_kernel W b S hs m (mt inv_mul_eq_one.mp ne)
  refine ⟨x*r,x*s*x⁻¹,P.moved _ k,?_,?_⟩
  · simpa only [mul_one,mul_inv_cancel_left] using
      (l.trans_eq (P.left x r 1 (x⁻¹*y)).symm)
  rw [inv_mul_cancel_right]
  simpa only [mul_inv_cancel_left] using
    (P.left x r s (x⁻¹*y)).le.trans t

end
end IU1077.Spin
