import IU1077GenuineSpins
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} (hg : ¬ IsOfFinOrder g)
  (eq : zpowers w = axisGroup g)
include h hg eq in
/-- Injectivity radius of the actual group quotient tends to infinity.
The entire normal closure is controlled, with no bound on area. -/
theorem large_systole (t : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ r ∈ normalClosure ({w^n} : Set L.Q),
      r ≠ 1 → ∀ x, t < (metric L).d x (r*x) := by
  obtain ⟨δ,hh⟩ := h.hyperbolic
  obtain ⟨C,line⟩ := (metric L).linear_axis hh (primitive_regular hg eq)
  let K := t + (metric L).slack w C δ
  refine ⟨2*(K+100*(metric L).span w C δ)*(metric L).width δ,?_⟩
  intro n hn r hr ne x
  exact Nat.lt_of_add_lt_add_right (kernel_long h hg eq hh line n K x hr ne hn)

theorem next_kernel (u v : Seed) (e : ¬ IsOfFinOrder (L.π u)) (n : ℕ) (x : Seed) :
    (L.odd u v n).π x = 1 ↔ L.π x ∈ normalClosure ({(L.π v)^n} : Set L.Q) := by
  refine Iff.trans (QuotientGroup.eq_one_iff (N := (L.odd u v n).N) x) ?_
  change L.π x ∈ normalClosure (L.powerWords u v n) ↔ _
  rw [Level.powerWords,ite_eq_right e]

theorem projection_length (A : Stage) {x : Seed} {m : ℕ} (hx : x ∈ seedWords.ball m) :
    (metric A).d 1 (A.π x) ≤ m := by
  rw [Alphabet.d_le,inv_one,one_mul,metric,Alphabet.project_ball]
  exact mem_image_of_mem _ hx

include h
theorem protected_power {u v : Seed} (e : ¬ IsOfFinOrder (L.π u))
    (f : zpowers (L.π v) = axisGroup (L.π u)) (R : ℕ) :
    ∃ N : ℕ, ∀ n, N < n → keeps L (L.odd u v n) (seedWords.ball R) := by
  obtain ⟨N,hN⟩ := large_systole h e f (R+R)
  refine ⟨N,?_⟩
  intro n hn x hx y hy he
  have hm : (L.odd u v n).π (x⁻¹*y) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  have z := (next_kernel u v e n _).mp hm
  have p := projection_length L (seedWords.ball_mul (seedWords.ball_inv hx) hy)
  by_contra bad
  have ne : L.π (x⁻¹*y) ≠ 1 := by rw [map_mul,map_inv,Ne,inv_mul_eq_one]; exact bad
  have l := hN n hn _ z ne 1
  rw [mul_one] at l
  exact l.not_ge p

end
end IU1077.Cap.Filling
