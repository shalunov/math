import IU1077MarkCut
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

theorem before_cut {x : G} {i k : ℤ} (a : P.IsCut M f x i) (l : i < k) :
    P.d (f k) (f k) x ≤ 2*M := by
  have p := not_lt.mp (mt (a (k-1)).mpr (show ¬k-1 < i by omega))
  simpa using P.mark_behind u p

theorem after_cut {x : G} {i k : ℤ} (a : P.IsCut M f x i) (l : k+1 < i) :
    P.d (f k) (f (k+1)) x ≤ M := (P.past_next u ((a _).mp l)).1

omit u in
def Similar (M : ℕ) (i j : ℕ) := i ≤ j + 3*M ∧ j ≤ i + 3*M

omit u in
theorem near_jump {x y : G} {k : ℤ} (l : P.d (f k) (f k) x ≤ 2*M)
    (r : P.d (f k) (f (k+1)) y ≤ M) :
    Similar M (P.jump f k) (P.d (f k) x y) := by
  have a := P.tri (f k) (f k) x (f (k+1))
  have b := P.tri (f k) x y (f (k+1))
  rw [P.sym _ y (f (k+1))] at b
  have c := P.tri (f k) x (f k) y
  rw [P.sym _ x (f k)] at c
  have d := P.tri (f k) (f k) (f (k+1)) y
  unfold Similar jump
  omega

theorem sees {x y : G} {i j k : ℤ}
    (a : P.IsCut M f x i) (b : P.IsCut M f y j) (l : i < k) (r : k+1 < j) :
    97*M < P.d (f k) x y ∧ Similar M (P.jump f k) (P.d (f k) x y) := by
  have t := P.near_jump (P.before_cut u a l) (P.after_cut u b r)
  exact ⟨by have := u.large k; have := t.1; omega,t⟩

theorem segment_read {i j k : ℤ} (l : i ≤ k) (r : k < j) :
    Similar M (P.jump f k) (P.d (f k) (f i) (f j)) :=
  P.near_jump (P.mark_back u l) (P.mark_ahead u r).1

theorem recognize (c : P.Coherent) {i j : ℤ} {a : G} (l : i ≤ j)
    (big : 4*M < P.d a (f i) (f j)) :
    ∃ k, i ≤ k ∧ k < j ∧ P.R (f k) = P.R a ∧
      Similar M (P.jump f k) (P.d a (f i) (f j)) := by
  by_cases ex : ∃ k, i ≤ k ∧ k < j ∧ P.R (f k) = P.R a
  · obtain ⟨k,p,q,e⟩ := ex
    exact ⟨k,p,q,e,by rw [← c e]; exact P.segment_read u p q⟩
  push Not at ex
  exact (big.not_ge (P.mark_off u l ex)).elim

end
end IU1077.Spin
