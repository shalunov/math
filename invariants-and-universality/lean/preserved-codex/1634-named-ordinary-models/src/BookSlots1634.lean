import ImageEmbedding1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t X J U V i : ZFSet.{u}}

def SlotFor (M J u i : ZFSet.{u}) :=
  ∃ r ∈ M, ∃ z ∈ M, z = pair u r ∧ pair z i ∈ J

theorem slot_unique {u v} (f : Injects (prod X c) c J)
    (a : SlotFor M J u i) (b : SlotFor M J v i) : u = v := by
  obtain ⟨_,_,_,_,rfl,g⟩ := a
  obtain ⟨_,_,_,_,rfl,h⟩ := b
  exact (pair_inj.mp (f.2 _ _ _ g h)).1

include B in
theorem slot_escape {u Y} (s : StepBound M b c) (f : Injects (prod X c) c J)
    (j : J ∈ M) (x : X ∈ M) (k : u ∈ X) (y : AtMost M b Y) :
    ∃ i ∈ c, SlotFor M J u i ∧ i ∉ Y := by
  have m := B.transitive x k
  have ym := y.1
  by_contra no
  let F := relation c Y (fun r i => ∃ z ∈ M, z = pair u r ∧ pair z i ∈ J)
  have fm : F ∈ M := B.rel s.mem ym (by internal_def)
  apply s.next.2.1.2 _ s.next.1
  apply B.compose s.mem s.base.mem (Y := Y) _ y.2
  refine ⟨_,fm,⟨fun _ t => (mem_sep.mp t).1,?_⟩,?_⟩
  · intro r l
    obtain ⟨z,v,_⟩ := f.1.2 _ (pair_mem_prod.mpr ⟨k,l⟩)
    have rm := B.transitive s.mem l
    have a := B.space.pairing m rm
    have n : z ∈ Y := Classical.byContradiction (fun d =>
      no ⟨z,(pair_mem_prod.mp (f.1.1 v)).2,⟨_,rm,_,a,rfl,v⟩,d⟩)
    refine ⟨z,rel_mem.mpr ⟨l,n,_,a,rfl,v⟩,?_⟩
    intro z' w
    obtain ⟨_,_,_,_,rfl,q⟩ := rel_mem.mp w
    exact func_single f.1 q v
  intro r t z e g
  obtain ⟨_,_,_,_,rfl,p⟩ := rel_mem.mp e
  obtain ⟨_,_,_,_,rfl,q⟩ := rel_mem.mp g
  exact (pair_inj.mp (f.2 _ _ _ p q)).2

include B in
theorem StepBound.bound_set (s : StepBound M b c) (inf : omega ∈ c)
    (h : AtMost M b X) (k : X ⊆ c) : ∃ i ∈ c, X ⊆ i := by
  let E := relation c c (fun i j => i = j)
  have m : E ∈ M := B.rel s.mem s.mem (by internal_def)
  obtain ⟨i,l,t⟩ := s.bounded_past B (X := c) inf m h.1 h.2 (by
    intro x u
    have y := k u
    exact mem_sep.mpr ⟨y,_,B.transitive s.mem y,y,rel_mem.mpr ⟨y,y,rfl⟩⟩)
  refine ⟨i,l,?_⟩
  intro x u
  obtain ⟨_,_,_,a,r⟩ := mem_sep.mp (t u)
  exact (rel_mem.mp r).2.2 ▸ a

end IU1634.Internal
