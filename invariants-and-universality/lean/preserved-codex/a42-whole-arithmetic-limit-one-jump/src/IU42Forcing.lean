/-
A strategy for the second player permits forcing every sufficiently
far-out interval. The proof applies to the actual countable move codec.
-/
import IU42Game

open IUA11.Game
set_option autoImplicit false
noncomputable section

namespace IUA42.IntervalGame

def answer (s : Strategy) (p : List ℕ) (a : ℕ) := s (p ++ [a])
def nextHist (s : Strategy) (p : List ℕ) (a : ℕ) := p ++ [a,answer s p a]

def Realizes (s : Strategy) (n : ℕ) (p : List ℕ) (i : Bool) (I : IV) (a : ℕ) : Prop :=
  (offer n a).1 = i ∧ Good n (offer n a).2 ∧ chosen n a (answer s p a) = I

def CanForce (s : Strategy) (n : ℕ) (p : List ℕ) (i : Bool) (I : IV) :=
  ∃ a, Realizes s n p i I a

theorem spaced {B : IV → Prop} (h : ∀ M : ℕ, ∃ I : IV, M ≤ I.1 ∧ I.1 ≤ I.2 ∧ B I)
    (D : ℕ) : ∃ f : ℕ → IV, (∀ k, (f k).1 ≤ (f k).2 ∧ B (f k)) ∧
      ∀ j k, j < k → (f j).2 + D < (f k).1 := by
  choose u hu using h
  let f : ℕ → IV := fun k => Nat.rec (motive := fun _ => IV) (u 0)
    (fun _ I => u (I.2 + D + 1)) k
  have good (k) : (f k).1 ≤ (f k).2 ∧ B (f k) := by
    cases k with
    | zero => exact (hu 0).2
    | succ k => exact (hu ((f k).2+D+1)).2
  refine ⟨f,good,fun j k => ?_⟩
  induction k with
  | zero => exact fun h => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro hj
    have hn : (f k).2 + D < (f (k+1)).1 := (hu ((f k).2+D+1)).1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
    · exact lt_trans (ih hlt) (lt_of_le_of_lt
        (le_trans (good k).1 (Nat.le_add_right ..)) hn)
    · exact hn

theorem force_tail (s : Strategy) (n : ℕ) (p : List ℕ) (i : Bool) :
    ∃ M, ∀ I : IV, M ≤ I.1 → I.1 ≤ I.2 → CanForce s n p i I := by
  classical
  by_contra! h
  obtain ⟨f,hf,hsep⟩ := spaced h (6 * width n)
  let u : Menu n := fun j => f (name j)
  have hg : Good n u := by
    refine ⟨fun j => (hf (name j)).1,fun j k hjk => ?_⟩
    rcases lt_or_gt_of_ne (name_inj.ne hjk) with hlt|hgt
    · exact Or.inl (hsep _ _ hlt)
    · exact Or.inr (hsep _ _ hgt)
  let a := name ((i,u) : Offer n)
  let j := reply n (answer s p a)
  apply (hf (name j)).2
  refine ⟨a,?_⟩
  change (offer n a).1 = i ∧ Good n (offer n a).2 ∧ (offer n a).2 j = u j
  have ha : offer n a = (i,u) := offer_name _
  rw [ha]
  exact ⟨rfl,hg,rfl⟩

def threshold (s : Strategy) (n : ℕ) (p : List ℕ) (i : Bool) :=
  Classical.choose (force_tail s n p i)

def both (s : Strategy) (n : ℕ) (p : List ℕ) :=
  max (threshold s n p false) (threshold s n p true)

theorem le_both (s : Strategy) (n : ℕ) (p : List ℕ) (i : Bool) :
    threshold s n p i ≤ both s n p := by
  cases i
  · exact le_max_left ..
  · exact le_max_right ..

open Classical in
def forceAt (s : Strategy) (n : ℕ) (p : List ℕ) (i : Bool) (l r : ℕ) : ℕ :=
  if h : CanForce s n p i (l,r) then Classical.choose h else 0

theorem forceAt_ok {s : Strategy} {n : ℕ} {p : List ℕ} {i : Bool} {l r : ℕ}
    (hl : threshold s n p i ≤ l) (hr : l ≤ r) :
    Realizes s n p i (l,r) (forceAt s n p i l r) := by
  have h := Classical.choose_spec (force_tail s n p i) (l,r) hl hr
  rw [forceAt,dite_eq_left h]
  exact Classical.choose_spec h

end IUA42.IntervalGame
