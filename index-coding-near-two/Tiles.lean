module

public import Threshold
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

variable {i j k : I}

variable {d n m : ℕ}

structure Tile (d n : ℕ) where
  pts : Finset ℕ
  card : pts.card = d
  bound : ∀ t ∈ pts, t < n

namespace Tile

lemma ext {s t : Tile d n} (h : s.pts = t.pts) : s = t := by
  cases s; cases t
  congr

def push (h : n ≤ m) (s : Tile d n) : Tile d m where
  pts := s.pts
  card := s.card
  bound _ hx := (s.bound _ hx).trans_le h

def top (hd : d ≤ n) : Tile d n where
  pts := Ico (n-d) n
  card := by rw [Nat.card_Ico]; omega
  bound _ hx := (mem_Ico.mp hx).2

lemma top_disjoint (hd : d ≤ n) (s : Tile d (n-d)) :
    Disjoint (top hd).pts (push (Nat.sub_le _ _) s).pts := by
  apply disjoint_left.mpr
  intro t ht hs
  exact not_lt.mpr (mem_Ico.mp ht).1 (s.bound t hs)

def arc (hd : 0 < d) (hn : 2*d ≤ n) (i : ℕ) : Tile d n where
  pts := (range d).image (fun x => (i+x)%n)
  card := by
    rw [card_image_of_injOn,card_range]
    intro x hx y hy h
    have hx' := mem_range.mp hx
    have hy' := mem_range.mp hy
    exact (Nat.ModEq.add_left_cancel' i (show i+x ≡ i+y [MOD n] from h)).eq_of_lt_of_lt
      (by omega) (by omega)
  bound t ht := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact Nat.mod_lt _ (by omega)

lemma period (hd : 0 < d) (hn : 2*d ≤ n) (i : ℕ) :
    arc hd hn (i+n) = arc hd hn i := by
  apply ext
  apply image_congr
  intro x _
  dsimp only
  rw [show i+n+x=i+x+n by omega,Nat.add_mod_right]

lemma arc_disjoint (hd : 0 < d) (hn : 2*d ≤ n) (i j : ℕ) (hj : j ≤ n-2*d) :
    Disjoint (arc hd hn i).pts (arc hd hn (i+d+j)).pts := by
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,he⟩ := mem_image.mp hu
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  have he' : i+(d+j+y) ≡ i+x [MOD n] := by rw [← add_assoc,← add_assoc]; exact he
  have hh := (Nat.ModEq.add_left_cancel' i he').eq_of_lt_of_lt (by omega) (by omega)
  omega
end Tile
end Index
