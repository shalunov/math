import IU1077ChartGroup
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Route

def viaA : E →* Based := (vertexHom .a).comp dihedral.rangeRestrict
def viaB : E →* Based := (vertexHom .b).comp heisenberg.rangeRestrict

theorem viaA_mem {g : E} (hg : g ∈ V.a.K) : viaA g = vertexHom .a ⟨g,hg⟩ := by
  obtain ⟨x,rfl⟩ := hg
  exact congrArg (vertexHom .a) (Subtype.ext (DFunLike.congr_fun retract_a x))

theorem viaB_mem {g : E} (hg : g ∈ V.b.K) : viaB g = vertexHom .b ⟨g,hg⟩ := by
  obtain ⟨x,rfl⟩ := hg
  exact congrArg (vertexHom .b) (Subtype.ext (DFunLike.congr_fun retract_b x))

def reA (i : Slot) : (V.c i).K :=
  (Edge.ac i).endInc ⟨a (refl i),mem_zpowers _⟩
def reB (i : Slot) : (V.c i).K :=
  (Edge.bc i).endInc ⟨b (vec i),mem_zpowers _⟩

theorem glueA (i : Slot) :
    viaA (a (refl i)) = vertexHom (.c i) (reA i) := by
  rw [viaA_mem (g := a (refl i)) ⟨_,a_fixed i⟩]
  exact edge_glue (.ac i) ⟨_,mem_zpowers _⟩

theorem glueB (i : Slot) :
    viaB (b (vec i)) = vertexHom (.c i) (reB i) := by
  rw [viaB_mem (g := b (vec i)) ⟨_,b_fixed i⟩]
  exact edge_glue (.bc i) ⟨_,mem_zpowers _⟩

theorem mixed_image (i : Slot) : Commute (viaB (b (vec i))) (viaA (a (refl i))) := by
  rw [glueA,glueB]
  have h : Commute (reB i) (reA i) :=
    Subtype.ext (mixed (vec i,refl i) (paired i))
  exact h.map _

theorem small_factor {f : E →* Based}
    (ha : ∀ g : V.a.K, f g.val = vertexHom .a g)
    (hb : ∀ g : V.b.K, f g.val = vertexHom .b g)
    (i : Slot) (g : (V.c i).K) : f g.val = vertexHom (.c i) g := by
  have heA : f (reA i).val = vertexHom (.c i) (reA i) :=
    (ha ⟨_,⟨_,a_fixed i⟩⟩).trans ((viaA_mem ⟨_,a_fixed i⟩).symm.trans (glueA i))
  have heB : f (reB i).val = vertexHom (.c i) (reB i) :=
    (hb ⟨_,⟨_,b_fixed i⟩⟩).trans ((viaB_mem ⟨_,b_fixed i⟩).symm.trans (glueB i))
  obtain ⟨k,l,h⟩ := two_form (mixed (vec i,refl i) (paired i)) g.property
  have he : g = reB i ^ k * reA i ^ l := Subtype.ext h
  rw [he,Subgroup.coe_mul,Subgroup.coe_zpow,Subgroup.coe_zpow,map_mul,map_zpow,map_zpow,
    heA,heB,map_mul,map_zpow,map_zpow]

end Route

end
end IU1077.Cap.Development
