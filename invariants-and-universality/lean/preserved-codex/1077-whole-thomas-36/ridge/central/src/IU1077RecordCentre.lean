import IU1077LogSimple
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable (D : Ledger L)
def coordinates : FreeCentre →* Extension D :=
  (liftRecord D).comp (MonoidHom.inr Seed FreeCentre)

theorem faithful_coordinates : Injective (coordinates D) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z h
  exact D.vertical z ((QuotientGroup.eq_one_iff _).mp h)

theorem range_coordinates : (coordinates D).range = (forget D).ker := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact MonoidHom.mem_ker.mpr (map_one L.π)
  intro y hy
  obtain ⟨⟨x,w⟩,rfl⟩ := QuotientGroup.mk'_surjective D.K y
  have e : L.π x = 1 := MonoidHom.mem_ker.mp hy
  obtain ⟨z,hz⟩ := (D.domain x).mp ((QuotientGroup.eq_one_iff x).mp e)
  refine ⟨z⁻¹*w,?_⟩
  change liftRecord D (1,z⁻¹*w) = liftRecord D (x,w)
  rw [show (x,w) = (x,1)*(1,w) by simp,map_mul,record_value D hz,
    ← map_mul,Prod.mk_mul_mk,one_mul]

theorem centre_kernel (hc : Subgroup.center L.Q = ⊥) :
    (forget D).ker = Subgroup.center (Extension D) := by
  apply le_antisymm (central_forget D)
  intro x hx
  have v := map_center_le_center (forget_onto D) (mem_map.mpr ⟨x,hx,rfl⟩)
  rw [hc,mem_bot] at v
  exact MonoidHom.mem_ker.mpr v

def centre_equiv (hc : Subgroup.center L.Q = ⊥) :
    Subgroup.center (Extension D) ≃* FreeCentre :=
  (MulEquiv.subgroupCongr ((range_coordinates D).trans (centre_kernel D hc)).symm).trans
    (MonoidHom.ofInjective (faithful_coordinates D)).symm

def FullLog := ∀ z : FreeCentre, ∃ x ∈ _root_.commutator Seed, (x,z) ∈ D.K

theorem coordinates_derived (g : FullLog D) :
    (forget D).ker ≤ _root_.commutator (Extension D) := by
  rw [← range_coordinates]
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,hx,e⟩ := g z⁻¹
  have v := record_value D e
  rw [inv_inv] at v
  change liftRecord D (1,z) ∈ _
  rw [← v]
  let i := (liftRecord D).comp (MonoidHom.inl Seed FreeCentre)
  have sub : (_root_.commutator Seed).map i ≤ _root_.commutator (Extension D) := by
    unfold _root_.commutator
    rw [Subgroup.map_commutator]
    exact commutator_mono le_top le_top
  exact sub (mem_map.mpr ⟨x,hx,rfl⟩)

end
end IU1077.Cap.Filling
