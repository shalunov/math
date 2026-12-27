import IU1077RadialDescent
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

variable {o x y p q : Pt} {k : ℕ}

/-- Membership in the kth slice of the interval from o to x. -/
def Slice (o x : Pt) (k : ℕ) (p : Pt) : Prop :=
  gap o p = k ∧ k + gap p x = gap o x

theorem Slice.extend (h : Slice o p k x) (a : Parent o y p) : Slice o y k x := by
  have := tri o x y
  have := tri x p y
  have := a.1.symm.bound
  have := a.2
  exact ⟨h.1,by have := h.1; have := h.2; omega⟩

theorem Slice.step (h : Slice o x k p) (l : k < gap o x) :
    ∃ a, Parent o x a ∧ Slice o a k p := by
  obtain ⟨u,v⟩ := h
  obtain ⟨a,hx,he⟩ := peel (by rw [sym x p]; omega : 0 < gap x p)
  rw [sym a p,sym x p] at he
  have := tri o p a
  have := hx.near o
  exact ⟨a,⟨hx,by omega⟩,u,by omega⟩

theorem slice_bound (e : gap o x = gap o y) (l : gap x y ≤ 5)
    (a : Slice o x k p) (b : Slice o y k q) : gap p q ≤ 5 := by
  induction m : gap o x generalizing x y with
  | zero =>
    have := a.2; have := b.2
    rw [eq_zero (by omega : gap p x = 0),eq_zero (by omega : gap q y = 0)]
    exact l
  | succ n ih =>
    by_cases h : k < gap o x
    · obtain ⟨u,hu,ap⟩ := a.step h
      obtain ⟨v,hv,bq⟩ := b.step (by omega)
      have := hu.2; have := hv.2
      exact ih (by omega) (parent_bound e l hu hv) ap bq (by omega)
    have := a.2; have := b.2
    rw [eq_zero (by omega : gap p x = 0),eq_zero (by omega : gap q y = 0)]
    exact l

theorem approach (h : 2*k + gap x y ≤ gap o x + gap o y) :
    ∃ p q, Slice o x k p ∧ Slice o y k q ∧ gap p q ≤ 5 := by
  induction hn : gap x y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    have aux {a b} (d : Drops o a b) (s : gap a b = n)
        (g : 2*k + gap a b ≤ gap o a + gap o b) :
        ∃ p q, Slice o a k p ∧ Slice o b k q ∧ gap p q ≤ 5 := by
      obtain ⟨u,hu,t⟩ := d
      have := hu.2
      obtain ⟨p,q,ap,bq,hg⟩ := ih (gap u b) (by omega) (x := u) (y := b) (by omega) rfl
      exact ⟨p,q,ap.extend hu,bq,hg⟩
    by_cases r : Drops o x y
    · exact aux r hn h
    by_cases s : Drops o y x
    · obtain ⟨q,p,bq,ap,hg⟩ := aux s (by rwa [sym]) (by rw [sym y x]; omega)
      exact ⟨p,q,ap,bq,by rwa [sym]⟩
    have := no_drop_le r
    have := no_drop_le s
    have l : gap x y ≤ 5 := by
      by_contra hn
      exact (descent (o := o) (x := x) (y := y) (by omega)).elim r s
    obtain ⟨p,u,v⟩ := cut (x := o) (y := x) (m := k) (by omega)
    obtain ⟨q,w,t⟩ := cut (x := o) (y := y) (m := k) (by omega)
    have ap : Slice o x k p := ⟨u,by omega⟩
    have bq : Slice o y k q := ⟨w,by omega⟩
    exact ⟨p,q,ap,bq,slice_bound (by omega) l ap bq⟩

theorem radial_four (x y z o : Pt) :
    gap x y + gap z o ≤ max (gap x z + gap y o) (gap x o + gap y z) + 16 := by
  let k := min ((gap o x + gap o z - gap x z)/2) ((gap o y + gap o z - gap y z)/2)
  have a := tri x o z
  have b := tri y o z
  rw [sym x o] at a
  rw [sym y o] at b
  obtain ⟨p,u,hp,hu,l⟩ := approach (o := o) (x := x) (y := z) (k := k) (by unfold k; omega)
  obtain ⟨q,v,hq,hv,m⟩ := approach (o := o) (x := y) (y := z) (k := k) (by unfold k; omega)
  have s := slice_bound rfl (by rw [zero]; decide) hu hv
  have := tri p u v; have := tri p v q
  rw [sym v q] at this
  have t := tri x p q
  rw [sym x p] at t
  have := tri x q y
  rw [sym z o,sym x o,sym y o]
  have := hp.2; have := hq.2
  unfold k at *
  omega

end
end IU1077.Cap.Development.Radial
