import IU1077ShortResidue
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

/-- Every conjugate of the chosen generator back into the same
cyclic subgroup comes from a member of that subgroup. -/
def SelfNormal {G : Type} [Group G] (x : G) :=
  ∀ y : G, MulAut.conj y x ∈ zpowers x → y ∈ zpowers x

theorem bands (l k e : ℕ) :
    ∃ q N : ℕ, 0 < q ∧ ∀ n, N < n →
      2*(100*((2*(n/q+q)*l)+e+1)+100*e)*k < n := by
  let q := 800*l*k+1
  let m := 2*(100*(2*q*l+e+1)+100*e)*k
  refine ⟨q,2*m,Nat.succ_pos _,?_⟩
  intro n hn
  have t := Nat.div_mul_le_self n q
  have r : 2*(2*(100*((2*(n/q+q)*l)+e+1)+100*e)*k) = (n/q)*(800*l*k)+2*m := by
    unfold m
    ring
  have u : n/q*(800*l*k) ≤ n := (Nat.mul_le_mul_left _ (show 800*l*k ≤ q from
    Nat.le_succ _)).trans t
  omega

variable {G : Type} [Group G] (W : Alphabet G)

theorem difference_bound (w : G) {i j m : ℕ} (l : i ≤ m) (r : j ≤ m) :
    W.d 1 (w^i*(w^j)⁻¹) ≤ 2*m*W.d 1 w := by
  have t := W.length_mul (w^i) ((w^j)⁻¹)
  rw [W.inv_length] at t
  rw [two_mul,Nat.add_mul]
  exact t.trans (Nat.add_le_add ((W.length_pow ..).trans (Nat.mul_le_mul_right _ l))
    ((W.length_pow ..).trans (Nat.mul_le_mul_right _ r)))

end
end IU1077.Alphabet
