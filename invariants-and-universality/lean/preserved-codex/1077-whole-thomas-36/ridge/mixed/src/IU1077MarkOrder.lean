import IU1077MarkedLine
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

theorem past_all {x : G} {i j : ℤ} (l : i ≤ j) (h : 5*M < P.d (f j) (f j) x) :
    5*M < P.d (f i) (f i) x := by
  obtain ⟨n,e⟩ : ∃ n : ℕ, j = i+n := ⟨(j-i).toNat,by omega⟩
  subst j
  clear l
  induction n with
  | zero => simpa only [Int.natCast_zero,Int.add_zero] using h
  | succ n ih =>
    rw [Int.natCast_succ,← add_assoc] at h
    exact ih (P.past_next u h).2

theorem mark_ahead {i j : ℤ} (l : i < j) : P.d (f i) (f (i+1)) (f j) ≤ M ∧
    99*M < P.d (f i) (f i) (f j) := by
  have h (k : ℤ) : 100*M < P.d (f k) (f k) (f (k+1)) := u.large k
  have e : P.d (f i) (f (i+1)) (f j) ≤ M := by
    by_cases q : i+1 = j
    · rw [q,P.zero]; omega
    have g := h (j-1)
    rw [sub_add_cancel] at g
    exact (P.past_next u (P.past_all u (show i+1 ≤ j-1 by omega) (by omega : 5*M <
      P.d (f (j-1)) (f (j-1)) (f j)))).1
  have q := P.tri (f i) (f i) (f j) (f (i+1))
  rw [P.sym _ (f j) (f (i+1))] at q
  have := h i
  exact ⟨e,by omega⟩

theorem mark_behind {x : G} {i : ℤ} (l : P.d (f i) (f i) x ≤ 5*M) :
    P.d (f (i+1)) (f (i+1)) x ≤ 2*M := by
  have r := u.large i
  unfold jump at r
  have z := u.size
  have q := P.tri (f i) (f i) x (f (i+1))
  have a := P.apart (u.move i) x (by omega)
  have b := u.small i (f (i+1)) (u.move i)
  have c := P.tri (f (i+1)) (f (i+1)) (f i) x
  rw [P.sym _ (f (i+1)) (f i),P.sym _ (f i) x] at c
  omega

theorem mark_back {i j : ℤ} (l : i ≤ j) : P.d (f j) (f j) (f i) ≤ 2*M := by
  by_cases e : i = j
  · rw [e,P.zero]; omega
  have k : P.d (f (j-1)) (f (j-1)) (f i) ≤ 5*M := by
    by_contra! big
    have r := P.past_all u (show i ≤ j-1 by omega) big
    rw [P.zero] at r
    omega
  simpa only [sub_add_cancel] using P.mark_behind u k

end
end IU1077.Spin
