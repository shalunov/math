import IU1852ActualBaireCylinderChildren

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

namespace BinaryNumbering

/-- Number nodes in breadth-first order, reading the reversed word.
A node numbered n has children numbered 2n+1 and 2n+2. -/
def revIndex : List Bool → ℕ
  | [] => 0
  | b :: s => 2 * revIndex s + (if b then 2 else 1)

theorem revIndex_injective : Injective revIndex := by
  intro s
  induction s with
  | nil =>
    rintro (_ | ⟨b,t⟩) h
    · rfl
    · cases b <;> simp [revIndex] at h
  | cons a s ih =>
    rintro (_ | ⟨b,t⟩) h
    · cases a <;> simp [revIndex] at h
    · cases a <;> cases b <;> simp only [revIndex, Bool.false_eq_true, if_false, if_true] at h
      · exact congrArg (List.cons false) (ih (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih (by omega))

def index (t : List Bool) := revIndex t.reverse

theorem index_injective : Injective index :=
  revIndex_injective.comp List.reverse_injective

theorem index_child (t : List Bool) (b : Bool) :
    index (t ++ [b]) = 2 * index t + (if b then 2 else 1) := by
  simp [index, revIndex]

end BinaryNumbering

open BinaryNumbering

/-- The recursive labeling in the binary case of Multiple gaps, Theorem 7.
At each node the next split avoids the entire finite set of labels chosen
earlier, including those in other branches. -/
theorem binary_fresh_recursion {N : Type*} {X : Type*} (root : X)
    (step : X → N → (Bool → X) → Prop)
    (hs : ∀ x (F : Set N), F.Finite → ∃ k, k ∉ F ∧ ∃ c, step x k c) :
    ∃ (u : List Bool → N) (v : List Bool → X), Injective u ∧ v [] = root ∧
      ∀ t, step (v t) (u t) (fun i => v (t ++ [i])) := by
  classical
  let Y := N × (Bool → X)
  let node (n : ℕ) (g : ∀ k, k < n → Y) : X :=
    if h : n = 0 then root else (g ((n-1)/2) (by omega)).2 (decide (n % 2 = 0))
  let seen (n : ℕ) (g : ∀ k, k < n → Y) : Set N :=
    range (fun j : Fin n => (g j.val j.isLt).1)
  have hnext (n : ℕ) (g : ∀ k, k < n → Y) :
      ∃ z : Y, z.1 ∉ seen n g ∧ step (node n g) z.1 z.2 := by
    obtain ⟨k,hk,c,hc⟩ := hs (node n g) (seen n g) (finite_range _)
    exact ⟨(k,c),hk,hc⟩
  choose next fresh valid using hnext
  let a : ℕ → Y := Nat.lt_wfRel.wf.fix (C := fun _ => Y) next
  let before (n : ℕ) : ∀ k, k < n → Y := fun k _ => a k
  have ha (n : ℕ) : a n = next n (before n) :=
    Nat.lt_wfRel.wf.fix_eq (C := fun _ => Y) next n
  have newLabel (m n : ℕ) (h : m < n) : (a n).1 ≠ (a m).1 := by
    have hnot : (a n).1 ∉ seen n (before n) := (ha n).symm ▸ fresh n (before n)
    exact fun e => hnot ⟨⟨m,h⟩,e.symm⟩
  let v (t : List Bool) := node (index t) (before (index t))
  have child (t : List Bool) (b : Bool) : v (t ++ [b]) = (a (index t)).2 b := by
    let n := index (t ++ [b])
    have eq : n = 2 * index t + (if b then 2 else 1) := index_child t b
    have hn : n ≠ 0 := by cases b <;> simp at eq <;> omega
    have parent : (n-1)/2 = index t := by cases b <;> simp at eq <;> omega
    have digit : decide (n % 2 = 0) = b := by cases b <;> simp at eq ⊢ <;> omega
    change node n (before n) = _
    simp only [node,dif_neg hn,before,parent,digit]
  refine ⟨fun t => (a (index t)).1,v,?_,rfl,?_⟩
  · intro s t h
    apply index_injective
    rcases lt_trichotomy (index s) (index t) with hlt | he | hgt
    · exact (newLabel _ _ hlt h.symm).elim
    · exact he
    · exact (newLabel _ _ hgt h).elim
  · intro t
    rw [funext (child t)]
    change step (v t) (a (index t)).1 (a (index t)).2
    rw [ha (index t)]
    exact valid (index t) (before (index t))

#print axioms binary_fresh_recursion

end InvariantsUniversality.Return.CountableSeparation
