import IU1077MarkOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K M : ℕ} (P : Spin G K)
variable {f : ℤ → G} (u : P.Marked M f)
include u

theorem mark_off {a : G} {i j : ℤ} (l : i ≤ j)
    (away : ∀ k : ℤ, i ≤ k → k < j → P.R (f k) ≠ P.R a) :
    P.d a (f i) (f j) ≤ 4*M := by
  by_cases small : P.d a (f i) (f j) ≤ 2*M
  · omega
  have ex : ∃ n : ℕ, ∃ k : ℤ, i ≤ k ∧ k ≤ j ∧ k = i + n ∧ 2*M < P.d a (f i) (f k) :=
    ⟨(j-i).toNat,j,l,le_rfl,by omega,by omega⟩
  obtain ⟨k,ik,kj,kn,hk⟩ := Nat.find_spec ex
  have sz := u.size
  have big : i < k := by
    by_contra! e
    rw [le_antisymm e ik,P.zero] at hk
    omega
  have m : P.d a (f i) (f (k-1)) ≤ 2*M := by
    by_contra! ne
    exact Nat.find_min ex (show (k-1-i).toNat < Nat.find ex by omega)
      ⟨k-1,by omega,by omega,by omega,ne⟩
  have c := u.small (k-1) a (away (k-1) (by omega) (by omega))
  rw [sub_add_cancel] at c
  have t := P.tri a (f i) (f (k-1)) (f k)
  by_cases e : k = j
  · subst j; omega
  have no := away k ik (by omega)
  have g := P.apart no.symm (f i) (by omega)
  have q := P.tri (f k) (f k) (f i) a
  have z := P.mark_back u ik
  have y := P.tri (f k) (f k) a (f j)
  rw [P.sym _ a (f j)] at y
  have r := (P.mark_ahead u (show k < j by omega)).2
  have v := P.apart no (f j) (by omega)
  have w := P.tri a (f i) (f k) (f j)
  rw [P.sym _ (f k) (f j)] at w
  omega

end
end IU1077.Spin
