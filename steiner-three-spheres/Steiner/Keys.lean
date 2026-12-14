module
public import Steiner.Distinct
public import Steiner.Repeat

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

open scoped Classical

abbrev Index := I × I × I
abbrev Pair := I × I

def Sorted (p : Index) : Prop :=
  p.1 < p.2.1 ∧ p.2.1 < p.2.2

def Doubled (p : Index) : Prop :=
  p.1 = p.2.1 ∧ p.1 ≠ p.2.2

def Up (p : Pair) : Prop := p.1 < p.2

namespace Frame

variable (T : Frame)

def enabled (p : Index) : Prop :=
  (Sorted p ∧ T.permitted p.1 p.2.1 p.2.2) ∨ (Doubled p ∧ T.δ p.1 p.2.2 < 0)

def edge (p : Pair) : Prop := Up p ∧ T.δ p.1 p.2 = 0

abbrev Key := {p : Index // T.enabled p}
abbrev Touch := {e : Pair // T.edge e}

def h := Nat.card T.Touch

def bad (i j : I) : ℕ :=
  (if T.δ i j < 0 then 1 else 0) + (if T.δ i j = 0 then 1 else 0)

lemma bad_one {i j : I} (h : T.δ i j ≤ 0) : T.bad i j = 1 := by
  rcases h.eq_or_lt with eq|lt
  · simp [bad, eq]
  simp [bad, lt, lt.ne]

lemma bad_zero {i j : I} (h : 0 < T.δ i j) : T.bad i j = 0 := by
  simp [bad, not_lt.mpr h.le, h.ne']

theorem reject {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : T.δ i j ≤ 0) : 0 < T.δ i k := by
  apply T.δ_pos
  apply T.matching ij ik jk
  by_contra! hn
  exact (T.δ_pos hn).not_ge h

lemma local_count {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (if T.permitted i j k then 1 else 0) + T.bad i j + T.bad i k + T.bad j k = 1 := by
  unfold permitted
  by_cases u : 0 < T.δ i j
  · by_cases v : 0 < T.δ i k
    · by_cases w : 0 < T.δ j k
      · simp [u,v,w,T.bad_zero u,T.bad_zero v,T.bad_zero w]
      simp [u,v,w,T.bad_zero u,T.bad_zero v,T.bad_one (le_of_not_gt w)]
    have a := le_of_not_gt v
    have b := T.reject ik.symm jk.symm ij (by rw [T.δ_sym]; exact a)
    rw [T.δ_sym] at b
    simp [v,T.bad_zero u,T.bad_one a,T.bad_zero b]
  have a := le_of_not_gt u
  have b := T.reject ij ik jk a
  have c := T.reject ij.symm jk ik (by rw [T.δ_sym]; exact a)
  simp [u,T.bad_one a,T.bad_zero b,T.bad_zero c]

theorem key_sum :
    Nat.card T.Key =
      ((if T.permitted 0 1 2 then 1 else 0) +
      (if T.permitted 0 1 3 then 1 else 0) +
      (if T.permitted 0 2 3 then 1 else 0) +
      (if T.permitted 1 2 3 then 1 else 0)) +
      ((if T.δ 0 1 < 0 then 1 else 0) +
      (if T.δ 1 0 < 0 then 1 else 0) +
      (if T.δ 0 2 < 0 then 1 else 0) +
      (if T.δ 2 0 < 0 then 1 else 0) +
      (if T.δ 0 3 < 0 then 1 else 0) +
      (if T.δ 3 0 < 0 then 1 else 0) +
      (if T.δ 1 2 < 0 then 1 else 0) +
      (if T.δ 2 1 < 0 then 1 else 0) +
      (if T.δ 1 3 < 0 then 1 else 0) +
      (if T.δ 3 1 < 0 then 1 else 0) +
      (if T.δ 2 3 < 0 then 1 else 0) +
      (if T.δ 3 2 < 0 then 1 else 0)) := by
  have hs : (Finset.univ.filter (fun p : Index => p.1 < p.2.1 ∧ p.2.1 < p.2.2)) =
      {(0,1,2), (0,1,3), (0,2,3), (1,2,3)} := by decide
  have hr : (Finset.univ.filter (fun p : Index => p.1 = p.2.1 ∧ p.1 ≠ p.2.2)) =
      {(0,0,1), (1,1,0), (0,0,2), (2,2,0), (0,0,3), (3,3,0), (1,1,2), (2,2,1), (1,1,3), (3,3,1), (2,2,3), (3,3,2)} := by decide
  unfold Key
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let f := fun p : Index => T.permitted p.1 p.2.1 p.2.2
  let g := fun p : Index => T.δ p.1 p.2.2 < 0
  have eq : (Finset.univ.filter T.enabled) =
      (Finset.univ.filter (fun p : Index => p.1 < p.2.1 ∧ p.2.1 < p.2.2)).filter f ∪
      (Finset.univ.filter (fun p : Index => p.1 = p.2.1 ∧ p.1 ≠ p.2.2)).filter g := by
    ext p
    simp [enabled, Sorted, Doubled, f, g]
  rw [eq, Finset.card_union_of_disjoint]
  · rw [hs, hr, Finset.card_filter, Finset.card_filter]
    simp (disch := decide) only [f, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hp.1.1.ne hq.1.1

theorem h_sum : T.h =
      (if T.δ 0 1 = 0 then 1 else 0) +
      (if T.δ 0 2 = 0 then 1 else 0) +
      (if T.δ 0 3 = 0 then 1 else 0) +
      (if T.δ 1 2 = 0 then 1 else 0) +
      (if T.δ 1 3 = 0 then 1 else 0) +
      (if T.δ 2 3 = 0 then 1 else 0) := by
  have he : (Finset.univ.filter (fun p : Pair => p.1 < p.2)) =
      {(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)} := by decide
  unfold h Touch
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have eq : Finset.univ.filter T.edge =
      (Finset.univ.filter (fun p : Pair => p.1 < p.2)).filter (fun p => T.δ p.1 p.2 = 0) := by
    ext p; simp [edge, Up]
  rw [eq, he, Finset.card_filter]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, add_assoc]

/-- The number of admissible canonical strict patterns plus two per
touching auxiliary pair is four. -/
theorem key_count : Nat.card T.Key + 2*T.h = 4 := by
  rw [T.key_sum, T.h_sum, T.δ_sym 1 0, T.δ_sym 2 0, T.δ_sym 3 0, T.δ_sym 2 1, T.δ_sym 3 1, T.δ_sym 3 2]
  have a0 := T.local_count (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  have a1 := T.local_count (i:=0) (j:=1) (k:=3) (by decide) (by decide) (by decide)
  have a2 := T.local_count (i:=0) (j:=2) (k:=3) (by decide) (by decide) (by decide)
  have a3 := T.local_count (i:=1) (j:=2) (k:=3) (by decide) (by decide) (by decide)
  unfold bad at *
  omega

end Frame
end Steiner
