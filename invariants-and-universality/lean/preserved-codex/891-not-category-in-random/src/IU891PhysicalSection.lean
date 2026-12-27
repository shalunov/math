import IU891NativeQuotient

/-! Precomposition of the given section on the exact internal tuple domain. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
open IU881
namespace IU891.CategoryBridge
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

variable {I D g a d q : M.obj}

def sectionGraph (M : Model.{u}) (I D g : M.obj) :=
  graphOn M D fun t => read M g (imageTuple M I t)

theorem section_mem (u : M.obj) :
    M.mem u (sectionGraph M I D g) ↔
      ∃ t, M.mem t D ∧ u = M.ordered t (read M g (imageTuple M I t)) :=
  mem_graph _ ((V.const g).rd (imageTupleV I (V.root M))) _

theorem section_edge :
    edge (sectionGraph M I D g) d q ↔
      M.mem d D ∧ q = read M g (imageTuple M I d) := by
  rw [edge_mem,section_mem]
  constructor
  · rintro ⟨t,ht,e⟩
    obtain ⟨rfl,k⟩ := op_inj (M:=M) e
    exact ⟨ht,k⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,h,rfl⟩

theorem arbitrary_map (domain : ∀ t, M.mem t D ↔ Internal884.DegreeTuple I t)
    (hg : Maps M (vectors M I) (IU882.Q M) g) :
    Internal884.ArbitraryMap I (sectionGraph M I D g) := by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := (section_mem _).mp hu
    have tdeg := (domain t).mp ht
    exact ⟨t,_,tdeg,target_iff.mpr (hg.2 _ (imageTuple_mem tdeg)),op_spec.mpr rfl⟩
  · intro t ht
    exact ⟨_,section_edge.mpr ⟨(domain t).mpr ht,rfl⟩⟩
  · exact fun _ _ _ u v => (section_edge.mp u).2.trans (section_edge.mp v).2.symm

theorem value_eq (ha : lists M I a) (z : Real M)
    (e : Internal884.Value I a (sectionGraph M I D g) (physicalRows I z) q) :
    read M g (vector M I a z) = q := by
  obtain ⟨t,st,ht⟩ := e
  rw [← sample_eq ha z st]
  exact (section_edge.mp ht).2.symm

end IU891.CategoryBridge
