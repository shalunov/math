import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Lattice.Fold

open Set Function
open scoped Classical

universe u v
namespace InvariantsUniversality.GregoryFragment

/-- One countable transitive Skolem-hull construction for the actual
finitary operations needed here. For each selected node include
its whole genuine countable member set, and close finite parameter
tuples after moving all of them into one late stage. -/
theorem countable_member_and_finite_operation_hull
    {A : Type u} {I : Type v} [Countable I]
    (seed : Set A) (counted : seed.Countable)
    (children : A→Set A) (childCount : ∀ a,(children a).Countable)
    (a : I→ℕ) (op : ∀ i,(Fin (a i)→A)→A) :
    ∃ H : Set A,H.Countable ∧ seed⊆H ∧
      (∀ x∈H,children x⊆H) ∧
      (∀ i (t : Fin (a i)→A),(∀ j,t j∈H) → op i t∈H) := by
  let Next (S : Set A) : Set A :=
    S ∪ (⋃ x : S,children x.val) ∪
      (⋃ i : I,range (fun t : Fin (a i)→S=>op i (Subtype.val∘t)))
  have this_le (S : Set A) : S⊆Next S := fun _ hx=>Or.inl (Or.inl hx)
  have count_next (S : Set A) (hS : S.Countable) : (Next S).Countable := by
    let : Countable S := hS.to_subtype
    have first : (⋃ x : S,children x.val).Countable :=
      Set.countable_iUnion (fun x=>childCount x.val)
    have second : (⋃ i : I,range (fun t : Fin (a i)→S=>op i (Subtype.val∘t))).Countable :=
      Set.countable_iUnion (fun i=>Set.countable_range _)
    exact (hS.union first).union second
  let stage : ℕ→Set A := Nat.rec seed (fun _ S => Next S)
  have stageCount (n : ℕ) : (stage n).Countable := by
    induction n with
    | zero => exact counted
    | succ n ih => exact count_next (stage n) ih
  have mono : Monotone stage := monotone_nat_of_le_succ (fun n=>this_le (stage n))
  let H : Set A := ⋃ n,stage n
  refine ⟨H,Set.countable_iUnion stageCount,fun x hx=>mem_iUnion.mpr ⟨0,hx⟩,?_,?_⟩
  · intro x hx y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨x,hn⟩,hy⟩))⟩
  · intro i t ht
    have late (j : Fin (a i)) : ∃ n,t j∈stage n := mem_iUnion.mp (ht j)
    choose f hf using late
    let n := (Finset.univ : Finset (Fin (a i))).sup f
    let s (j : Fin (a i)) : stage n :=
      ⟨t j,mono (Finset.le_sup (f:=f) (Finset.mem_univ j)) (hf j)⟩
    exact mem_iUnion.mpr ⟨n+1,Or.inr
      (mem_iUnion.mpr ⟨i,⟨s,rfl⟩⟩)⟩

end InvariantsUniversality.GregoryFragment
