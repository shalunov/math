import IUGregoryActualRootMapLiteralSelector
import IUGregoryActualFBUClosedTreeMapCore
import IUGregoryFragmentRecords

namespace InvariantsUniversality.GregoryFragment
open Set Function Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.FBU
open scoped Classical Topology
universe u

def gregoryRawTreeLive (a : Baire) (w : Address) : Prop :=
  w.reverseRecOn True (fun v i yes=>yes ∧ a (Encodable.encode (v++[i]))=1)

@[simp] theorem gregoryRawTreeLive_root (a : Baire) : gregoryRawTreeLive a [] := by
  simp [gregoryRawTreeLive]

theorem gregoryRawTreeLive_child (a : Baire) (w : Address) (i : ℕ) :
    gregoryRawTreeLive a (w++[i]) ↔
      gregoryRawTreeLive a w ∧ a (Encodable.encode (w++[i]))=1 := by
  simp only [gregoryRawTreeLive,List.reverseRecOn_concat]

def sourceTreeFromTape (a : Baire) : RootedTree where
  carrier := {w | gregoryRawTreeLive a w}
  root := gregoryRawTreeLive_root a
  parent w i h := ((gregoryRawTreeLive_child a w i).mp h).1

theorem sourceTreeFromTape_node_clopen (w : Address) :
    IsClopen {a : Baire | w∈(sourceTreeFromTape a).carrier} := by
  induction w using List.reverseRecOn with
  | nil =>
    have eq : {a : Baire | []∈(sourceTreeFromTape a).carrier}=univ := by
      ext a
      exact ⟨fun _=>mem_univ a,fun _=>(sourceTreeFromTape a).root⟩
    rw [eq]
    exact isClopen_univ
  | append_singleton v i ih =>
    have e : {a : Baire | (v++[i])∈(sourceTreeFromTape a).carrier} =
        {a : Baire | v∈(sourceTreeFromTape a).carrier} ∩
          {a : Baire | a (Encodable.encode (v++[i]))=1} := by
      ext a
      exact gregoryRawTreeLive_child a v i
    rw [e]
    exact ih.inter ((isClopen_discrete ({1} : Set ℕ)).preimage (continuous_apply _))

theorem sourceTreeFromTape_surjective : Surjective sourceTreeFromTape := by
  intro T
  let a : Baire := fun n=>if ∃ w : Address, Encodable.encode w=n ∧ w∈T.carrier then 1 else 0
  have read (w : Address) : a (Encodable.encode w)=1↔w∈T.carrier := by
    dsimp [a]
    constructor
    · intro h
      split at h
      · rename_i yes
        obtain ⟨v,e,vLive⟩ := yes
        exact Encodable.encode_injective e ▸ vLive
      · contradiction
    · intro h
      have yes : ∃ v : Address,Encodable.encode v=Encodable.encode w ∧ v∈T.carrier :=
        ⟨w,rfl,h⟩
      exact ite_eq_left yes
  have e : (sourceTreeFromTape a).carrier=T.carrier := by
    ext w
    induction w using List.reverseRecOn with
    | nil =>
      exact ⟨fun _=>T.root,fun _=>(sourceTreeFromTape a).root⟩
    | append_singleton v i ih =>
      change gregoryRawTreeLive a (v++[i]) ↔ (v++[i])∈T.carrier
      rw [gregoryRawTreeLive_child,read]
      exact ⟨And.right,fun h=>⟨ih.mpr (T.parent v i h),h⟩⟩
  have ext (S T : RootedTree) : S.carrier = T.carrier → S = T := by
    cases S
    cases T
    intro h
    cases h
    rfl
  exact ⟨a, ext _ _ e⟩

theorem decodeMap_fiber_clopen (v w : Address) :
    IsClopen {z : Baire | decodeMap z v=w} :=
  (isClopen_discrete {n : ℕ | (Encodable.decode (α:=Address) n).getD []=w}).preimage
    (continuous_apply (Encodable.encode v))

theorem rootMap_closed {X : Type u} [TopologicalSpace X]
    (S T : X→RootedTree) (f : X→Address→Address)
    (nodesS : ∀ w,IsClopen {x | w∈(S x).carrier})
    (nodesT : ∀ w,IsClopen {x | w∈(T x).carrier})
    (fibres : ∀ v w,IsClopen {x | f x v=w}) :
    IsClosed {x | RootMap (S x) (T x) (f x)} := by
  have e : {x | RootMap (S x) (T x) (f x)} =
      {x | f x []=[]} ∩ {x | TreeMap (S x) (T x) (f x)} := by
    ext x
    constructor
    · rintro ⟨eq,edges⟩
      exact ⟨eq,eq.symm ▸ (T x).root,edges⟩
    · rintro ⟨eq,_,edges⟩
      exact ⟨eq,edges⟩
  rw [e]
  exact (fibres [] []).isClosed.inter (treeMap_closed S T f nodesS nodesT fibres)

def actualComparisonMapGraph (T : ValueList→RootedTree) :
    Set (Baire×(ValueList×Baire)) :=
  {p | RootMap (sourceTreeFromTape p.1) (T p.2.1) (decodeMap p.2.2)}

theorem actualComparisonMapGraph_closed (T : ValueList→RootedTree)
    (nodes : ∀ w,IsClopen {q | w∈(T q).carrier}) :
    IsClosed (actualComparisonMapGraph T) :=
  rootMap_closed (sourceTreeFromTape∘Prod.fst) (T∘Prod.fst∘Prod.snd) (decodeMap∘Prod.snd∘Prod.snd)
    (fun w=>(sourceTreeFromTape_node_clopen w).preimage continuous_fst)
    (fun w=>(nodes w).preimage (continuous_fst.comp continuous_snd))
    (fun v w=>(decodeMap_fiber_clopen v w).preimage (continuous_snd.comp continuous_snd))

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.sourceTreeFromTape_surjective
#print axioms InvariantsUniversality.GregoryFragment.actualComparisonMapGraph_closed
