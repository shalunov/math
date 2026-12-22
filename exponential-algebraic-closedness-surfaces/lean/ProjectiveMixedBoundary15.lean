module
public import ProjectivePencilCrossing15
public import Mathlib.Topology.Connected.Clopen
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Pivot15.Pencil
/-- A connected compactification boundary need only *meet* slow infinity:
some irreducible chart component then contains such a point but is not
contained in slow infinity. No incidence graph or smooth curves required. -/
theorem mixed_component {X I:Type} [TopologicalSpace X] [Finite I] (H E:Set X) (C:I→Set X)
    (closed:∀i,IsClosed (C i)) (he:IsClosed E) (ch:IsPreconnected H) (cover:H=⋃i,C i)
    (outside:(H\E).Nonempty) (inside:(H∩E).Nonempty):
    ∃i,(C i∩E).Nonempty ∧ (C i\E).Nonempty:=by
  classical
  by_contra! no
  let U:=⋃i:{i:I // ¬(C i∩E).Nonempty},C i
  have uc:IsClosed U:=isClosed_iUnion_of_finite (fun i=>closed i)
  have dis:Disjoint U E:=by
    apply disjoint_left.mpr
    rintro x hx ex
    obtain ⟨i,xi⟩:=mem_iUnion.mp hx
    exact i.prop ⟨x,xi,ex⟩
  have sub:H⊆U∪E:=by
    intro x hx;rw [cover] at hx;obtain ⟨i,mem⟩:=mem_iUnion.mp hx
    by_cases cut:(C i∩E).Nonempty
    · right;by_contra out;exact (Set.not_nonempty_iff_eq_empty.mpr (no i cut)) ⟨x,mem,out⟩
    left;exact mem_iUnion.mpr ⟨⟨i,cut⟩,mem⟩
  have empty:H∩(U∩E)=∅:=by rw [dis.inter_eq,inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp ch U E uc he sub empty with hu|he
  · obtain ⟨x,xH,xe⟩:=inside;exact disjoint_left.mp dis (hu xH) xe
  obtain ⟨x,xH,xe⟩:=outside;exact xe (he xH)
end EAC.ResultI.Pivot15.Pencil
end
