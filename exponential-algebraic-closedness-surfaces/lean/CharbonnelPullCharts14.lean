module
public import CharbonnelVerticalContract14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
variable {P:Family} {n:ℕ} {J:Type} (H:Ops P)

theorem Chart.trace_eq (A:Chart P n) {C:Set (Space A.dim)} (sub:C⊆A.dom) :
    A.inv '' C = A.carrier∩A.push ⁻¹' C := by
  ext z;constructor
  · rintro ⟨v,hv,rfl⟩;exact ⟨⟨v,sub hv,rfl⟩,by change A.inv v∘A.axis∈C;rw [A.left v (sub hv)];exact hv⟩
  rintro ⟨hz,hc⟩;exact ⟨A.push z,hc,(A.members hz).2⟩

def Chart.pull (A:Chart P n) (H:Ops P) (lt:A.dim<n) (C:Chart P A.dim) (sub:C.carrier⊆A.dom) : Chart P n where
  dim:=C.dim
  le:=C.le.trans A.le
  axis:=A.axis∘C.axis
  dom:=C.dom
  op:=C.op
  con:=C.con
  inv:=A.inv∘C.inv
  cont:=A.cont.comp C.cont (fun v hv=>sub ⟨v,hv,rfl⟩)
  left:=fun v hv=>by
    change (A.inv (C.inv v)∘A.axis)∘C.axis=v
    rw [A.left _ (sub ⟨v,hv,rfl⟩),C.left v hv]
  pos:=by
    rw [show (A.inv∘C.inv) '' C.dom=A.inv '' C.carrier from (Set.image_image A.inv C.inv C.dom).symm]
    rw [A.trace_eq sub];exact H.inter A.pos (H.pre A.axis C.pos)
  open_full:=fun eq=>False.elim (by have:=C.le;omega)

theorem Chart.pull_eq (A:Chart P n) (ht:A.dim<n) (C:Chart P A.dim) (sub:C.carrier⊆A.dom) :
    (A.pull H ht C sub).carrier=A.inv '' C.carrier := (Set.image_image A.inv C.inv C.dom).symm

theorem Match.subset_of_hit {X:J→Set (Space n)} {V:Set (Space n)} (h:Match V X) (j:J) {z:Space n}
    (hz:z∈V) (hi:z∈X j): V⊆X j := (h j).resolve_right (fun no=>(Set.disjoint_left.mp no hz hi))

/-- Pulling back markings uses only a coordinate projection and intersection,
not a positive complement or an assertion that chart inverses extend continuously. -/
theorem refine_chart (H:Ops P) [Fintype J] (A:Chart P n) (ht:A.dim<n) (ih:PartitionAt P A.dim)
    (X:J→Set (Space n)) (hx:∀j,P _ (X j)) : Atlas P A.carrier X := by
  classical
  let F:Option J →Set (Space A.dim):=fun j=>j.elim A.dom (fun l=>A.push '' (A.carrier∩X l))
  have pos:∀j,P _ (F j):=by
    rintro (_|j)
    · exact A.pos_dom H
    exact H.image A.axis (H.inter A.pos (hx j))
  obtain ⟨k,c,eq,matchC⟩:=ih _ F pos
  let Good:Fin k→Prop:=fun i=>(c i).carrier⊆A.dom
  let e:=Fintype.equivFin {i:Fin k//Good i}
  let new (i:{i:Fin k//Good i}):=A.pull H ht (c i.1) i.2
  have carrier (i:{i:Fin k//Good i}):(new i).carrier = A.inv '' (c i.1).carrier:=A.pull_eq H ht _ i.2
  have membership (v:Space A.dim) (hv:v∈A.dom) (j:J) : v∈F (some j) ↔ A.inv v∈X j := by
    constructor
    · rintro ⟨w,⟨hw,hxw⟩,rfl⟩;exact (A.members hw).2.symm ▸ hxw
    intro h;exact ⟨A.inv v,⟨⟨v,hv,rfl⟩,h⟩,A.left v hv⟩
  refine ⟨_,fun t=>new (e.symm t),?_,?_⟩
  · ext z;constructor
    · rintro ⟨v,hv,rfl⟩
      have hall:v∈⋃i,(c i).carrier:=eq ▸ mem_univ v
      obtain ⟨i,hi⟩:=mem_iUnion.mp hall
      let t:{i:Fin k//Good i}:=⟨i,Match.subset_of_hit (matchC i) none hi hv⟩
      exact mem_iUnion.mpr ⟨e t,by dsimp only [];rw [e.symm_apply_apply,carrier];exact ⟨v,hi,rfl⟩⟩
    intro hz;obtain ⟨t,hm⟩:=mem_iUnion.mp hz
    rw [carrier] at hm;obtain ⟨v,hv,rfl⟩:=hm
    exact ⟨v,(e.symm t).2 hv,rfl⟩
  intro t j;let i:=e.symm t
  obtain inc|out:=matchC i.1 (some j)
  · left;rw [show (new (e.symm t)).carrier=A.inv '' (c i.1).carrier from carrier i]
    rintro _ ⟨v,hv,rfl⟩;exact (membership v (i.2 hv) j).mp (inc hv)
  right;apply Set.disjoint_left.mpr;intro z hz hj
  rw [show (new (e.symm t)).carrier=A.inv '' (c i.1).carrier from carrier i] at hz
  obtain ⟨v,hv,rfl⟩:=hz
  exact Set.disjoint_left.mp out hv ((membership v (i.2 hv) j).mpr hj)

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
