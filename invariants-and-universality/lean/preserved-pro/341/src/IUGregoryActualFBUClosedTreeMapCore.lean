import IUGregoryActualGuardedRootedTreesAndBranches

namespace InvariantsUniversality.OpenJoining1042.FBU
open Set Function Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical Topology

private theorem pure_constant_clopen {X : Type*} [TopologicalSpace X] (P : Prop) :
    IsClopen {_x : X | P} := by
  by_cases h : P
  · simpa only [h,Set.ofPred_true] using (isClopen_univ : IsClopen (univ : Set X))
  · simpa only [h,Set.ofPred_false] using (isClopen_empty : IsClopen (∅ : Set X))

theorem clopen_implication {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClopen {x | P x}) (hQ : IsClopen {x | Q x}) :
    IsClopen {x | P x → Q x} := by
  have he : {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} := by
    ext x
    simp [imp_iff_not_or]
  rw [he]
  exact hP.compl.union hQ

def TreeMap (S T : RootedTree) (f : Address → Address) : Prop :=
  f [] ∈ T.carrier ∧ ∀ v w, TreeStep S.carrier v w → TreeStep T.carrier (f v) (f w)

theorem treeStep_clopen {X : Type*} [TopologicalSpace X] (S : X → RootedTree)
    (hS : ∀ w, IsClopen {x | w ∈ (S x).carrier}) (v w : Address) :
    IsClopen {x | TreeStep (S x).carrier v w} := by
  have he : {x | TreeStep (S x).carrier v w} =
      {x : X | ∃ i : ℕ, v = w ++ [i]} ∩ {x | v ∈ (S x).carrier} := by
    ext x
    simp [TreeStep, and_comm]
  rw [he]
  exact (pure_constant_clopen _).inter (hS v)

theorem treeMap_closed {X : Type*} [TopologicalSpace X] (S T : X → RootedTree)
    (f : X → Address → Address)
    (hS : ∀ w : Address, IsClopen {x | w ∈ (S x).carrier})
    (hT : ∀ w : Address, IsClopen {x | w ∈ (T x).carrier})
    (hf : ∀ v w : Address, IsClopen {x | f x v = w}) :
    IsClosed {x : X | TreeMap (S x) (T x) (f x)} := by
  have hRoot : IsClopen {x : X | f x [] ∈ (T x).carrier} :=
    select_clopen (fun x => f x []) (hf []) (fun q => {x | q ∈ (T x).carrier}) hT
  have hImageEdge (p q : Address) :
      IsClopen {x : X | TreeStep (T x).carrier (f x p) (f x q)} := by
    let U (v : Address) : Set X := {x | TreeStep (T x).carrier v (f x q)}
    have hU (v : Address) : IsClopen (U v) :=
      select_clopen (fun x => f x q) (hf q) (fun w => {x | TreeStep (T x).carrier v w})
        (fun w => treeStep_clopen T hT v w)
    exact select_clopen (fun x => f x p) (hf p) U hU
  have he : {x : X | TreeMap (S x) (T x) (f x)} =
      {x : X | f x [] ∈ (T x).carrier} ∩ ⋂ (v : Address) (w : Address),
        {x : X | TreeStep (S x).carrier v w → TreeStep (T x).carrier (f x v) (f x w)} := by
    ext x
    simp only [TreeMap,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [he]
  exact hRoot.isClosed.inter (isClosed_iInter fun v => isClosed_iInter fun w =>
    (clopen_implication (treeStep_clopen S hS v w) (hImageEdge v w)).isClosed)

end InvariantsUniversality.OpenJoining1042.FBU
