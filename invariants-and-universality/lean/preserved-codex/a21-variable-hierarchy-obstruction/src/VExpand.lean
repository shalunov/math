import VNames

/-! Iterate the actual occurrence maps down to any earlier stage. Flattening
those words gives exactly the full odometer word, and comparing the list of
old classes gives exactly the later inherited class. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

open Decoration
variable (T : Trees) (e : Tolerances)

def occurrences (m : ℕ) : (i : ℕ) → Row T (m+i) → List (Row T m)
  | 0,j => [j]
  | i+1,j => cat fun z => occurrences m i (old T e (m+i) j z)

def copies (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (frame T e (m+i)).grid.k * copies m i

theorem occurrence_length (m i : ℕ) (j : Row T (m+i)) :
    (occurrences T e m i j).length = copies T e m i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [occurrences,copies]
    exact cat_length fun z => ih (old T e (m+i) j z)

theorem reblocking (m i : ℕ) (j : Row T (m+i)) :
    ((occurrences T e m i j).map (name T e false m)).flatten = name T e false (m+i) j := by
  induction i with
  | zero => simp [occurrences]
  | succ i ih =>
    rw [occurrences,cat,List.map_flatten,List.flatten_flatten,List.map_ofFn,List.map_ofFn]
    change cat (fun z => ((occurrences T e m i (old T e (m+i) j z)).map
      (name T e false m)).flatten) = name T e false (m+i+1) j
    simp only [ih]
    rw [name]
    rfl

variable {m t : ℕ}

def trace (h : t ≤ rank T m) (i : ℕ) (j : Row T (m+i)) :=
  (occurrences T e m i j).map (π T h)

theorem trace_length (h : t ≤ rank T m) (i : ℕ) (j : Row T (m+i)) :
    (trace T e h i j).length = copies T e m i := by
  rw [trace,List.length_map,occurrence_length]

theorem trace_next (h : t ≤ rank T m) (i : ℕ) (j : Row T (m+i+1)) :
    trace T e h (i+1) j = cat (fun z => trace T e h i (old T e (m+i) j z)) := by
  unfold trace
  rw [occurrences,cat,List.map_flatten,List.map_ofFn]
  rfl

theorem propagated (h : t ≤ rank T m) (i : ℕ) (j k : Row T (m+i)) :
    π T (h.trans (rank_mono T (Nat.le_add_right m i))) j =
      π T (h.trans (rank_mono T (Nat.le_add_right m i))) k ↔
    trace T e h i j = trace T e h i k := by
  induction i with
  | zero => simp [trace,occurrences]
  | succ i ih =>
    have hh := h.trans (rank_mono T (Nat.le_add_right m i))
    rw [trace_next,trace_next]
    refine (product_equivalence T e hh j k).trans ?_
    constructor
    · intro he
      exact congrArg cat (funext fun z => (ih _ _).mp (he z))
    · intro he z
      exact (ih _ _).mpr (cat_inj
        (fun z => trace_length T e h i (old T e (m+i) j z))
        (fun z => trace_length T e h i (old T e (m+i) k z)) he z)

end ToralAbC.Nested.Variable
