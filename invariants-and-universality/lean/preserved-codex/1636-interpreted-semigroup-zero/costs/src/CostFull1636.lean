import CostPoint1636

/-! Attaining a family indexed by the actual internal aleph three
without weakening the ambient reduct or increasing the host size. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
  {Q : Obj U → Obj U → Obj U → Prop} {X F G : Obj U}

def FullCover {V : Ultra A} (Q : Obj V → Obj V → Obj V → Prop) :=
  ∃ H, ReductCover Q (card V theta) H

theorem UpperBound.full (u : UpperBound Q) (base : SmallReduct Q X F G) :
    FullCover Q := by
  obtain ⟨I,H,sub,⟨D,h⟩,legal,cover⟩ := u
  obtain ⟨i,rfl⟩ := onto U I
  obtain ⟨g,rfl⟩ := onto U H
  obtain ⟨b,hb⟩ := onto U (opair X (opair F G))
  let P (V : Ultra A) (j w : Obj V) :=
    (j ∈ obj V i ∧ Edge (obj V g) j w) ∨ (j ∉ obj V i ∧ w = obj V b)
  have l (j w : Name A) : Local (fun V => P V (obj V j) (obj V w)) := by
    unfold P
    open SectionName in
      exact (((raw j).belongs (raw i)).and ((raw g).edge (raw j) (raw w))).disj
        (((raw j).belongs (raw i)).neg.and ((raw w).equal (raw b)))
  have total (j) (_ : j ∈ card U theta) : ∃ w, P U j w := by
    by_cases hj : j ∈ obj U i
    · obtain ⟨w,_,ew⟩ := h.value hj
      exact ⟨w,.inl ⟨hj,ew⟩⟩
    · exact ⟨_,.inr ⟨hj,rfl⟩⟩
  obtain ⟨Z,L,a,k⟩ := Local.choose_graph (Q := P) l U _ total
  refine ⟨L,⟨Z,a⟩,?_,?_⟩
  · intro j w ew
    rcases k _ _ ew with h|h
    · exact legal _ _ h.2
    · exact ⟨X,F,G,h.2.trans hb,base⟩
  · intro Y B C guest
    obtain ⟨j,hj,T,M,N,r,t⟩ := cover Y B C guest
    obtain ⟨w,_,ew⟩ := a.value (sub j hj)
    have eq := h.unique ((k _ _ ew).resolve_right fun z => z.1 hj).2 r
    exact ⟨j,sub j hj,T,M,N,eq ▸ ew,t⟩

def ThreeCovers (U : Ultra A) :=
  FullCover (V := U) GroupReduct ∧ FullCover (V := U) LieReduct ∧
    FullCover (V := U) SemigroupReduct

theorem three_covers (a : Arithmetic U) : ThreeCovers U := by
  obtain ⟨X,F,g,l,s⟩ := point_reducts U
  obtain ⟨u,v,w⟩ := ambient_upper a
  exact ⟨u.full g,v.full l,w.full s⟩
end IU.Model1636.Extension
