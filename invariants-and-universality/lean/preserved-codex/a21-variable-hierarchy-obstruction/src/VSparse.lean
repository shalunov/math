import VBirth
import FSTwist

/-! A diagnostic for a slot code. If every position can see at most one
of a family of changes, decoration preserves this restriction. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

open Decoration

def Sparse {α ι : Type} (x : List α) (f : ι → List α) : Prop :=
  (∀ i, (f i).length = x.length) ∧
    ∀ (p : ℕ) i j, (f i)[p]? ≠ x[p]? → (f j)[p]? ≠ x[p]? → i = j

namespace Sparse
variable {α ι : Type} {x y : List α} {f g : ι → List α}

theorem fixed (u : List α) : Sparse u (fun _ : ι => u) :=
  ⟨fun _ => rfl,fun _ _ _ h => False.elim (h rfl)⟩

theorem append (hx : Sparse x f) (hy : Sparse y g) :
    Sparse (x ++ y) (fun i => f i ++ g i) := by
  refine ⟨fun i => by rw [List.length_append,List.length_append,hx.1,hy.1],?_⟩
  intro p i j
  by_cases h : p < x.length
  · rw [List.getElem?_append_left (show p < (f i).length by rw [hx.1]; exact h),
      List.getElem?_append_left (show p < (f j).length by rw [hx.1]; exact h),
      List.getElem?_append_left h]
    exact hx.2 p i j
  · rw [List.getElem?_append_right (show (f i).length ≤ p by rw [hx.1]; omega),
      List.getElem?_append_right (show (f j).length ≤ p by rw [hx.1]; omega),
      List.getElem?_append_right (le_of_not_gt h),hx.1,hx.1]
    exact hy.2 _ i j

theorem concatenate {m : ℕ} {u : Fin m → List α} {v : ι → Fin m → List α}
    (h : ∀ i, Sparse (u i) (fun j => v j i)) :
    Sparse (cat u) (fun j => cat (v j)) := by
  induction m with
  | zero => simp only [cat,List.ofFn_zero,List.flatten_nil]; exact fixed _
  | succ m ih =>
    have hh := ih (u := fun i => u i.succ) (v := fun j i => v j i.succ) (fun i => h _)
    unfold cat at hh ⊢
    simp only [List.ofFn_succ,List.flatten_cons]
    exact (h 0).append hh

theorem copies (h : Sparse x f) (m : ℕ) :
    Sparse (repeatWord m x) (fun i => repeatWord m (f i)) := by
  induction m with
  | zero => simp only [repeatWord,List.replicate_zero,List.flatten_nil]; exact fixed _
  | succ m ih =>
    unfold repeatWord at ih ⊢
    simp only [List.replicate_succ,List.flatten_cons]
    exact h.append ih

theorem decorated {n c : ℕ} {a : Angle} {l : ℕ}
    {u : Fin (Twist.blocks n a.q*c) → List Letter}
    {v : ι → Fin (Twist.blocks n a.q*c) → List Letter}
    (h : ∀ i, Sparse (u i) (fun j => v j i)) :
    Sparse (twist n a c l u) (fun j => twist n a c l (v j)) := by
  unfold twist
  apply concatenate
  intro m
  apply concatenate
  intro d
  apply concatenate
  intro i
  exact (fixed _).append (((h (finProdFinEquiv (d,i))).copies (l-1)).append (fixed _))

end Sparse

end ToralAbC.Nested.Variable
