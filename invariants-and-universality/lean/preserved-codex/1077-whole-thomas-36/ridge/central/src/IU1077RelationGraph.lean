import IU1077CentralIndependence
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

abbrev RecordGroup := Seed × FreeCentre

/-- A conjugacy-invariant integral assignment on the actual kernel in
Seed, recorded by its graph, with the same ambient group at every rank. -/
structure Ledger (L : Stage) where
  K : Subgroup RecordGroup
  normal : K.Normal
  domain : ∀ x, x ∈ L.N ↔ ∃ z, (x,z) ∈ K
  vertical : ∀ z, (1,z) ∈ K → z = 1

def emptyLedger : Ledger origin where
  K := ⊥
  normal := inferInstance
  domain x := by
    change x ∈ (⊥ : Subgroup Seed) ↔ _
    simp
  vertical := by simp

variable (D : Ledger L)
instance ledgerNormal : D.K.Normal := D.normal
abbrev Extension := RecordGroup ⧸ D.K
abbrev liftRecord : RecordGroup →* Extension D := QuotientGroup.mk' _

def forget : Extension D →* L.Q :=
  QuotientGroup.lift D.K (L.π.comp (MonoidHom.fst _ _)) (by
    rintro ⟨x,z⟩ h
    apply MonoidHom.mem_ker.mpr
    exact (QuotientGroup.eq_one_iff x).mpr ((D.domain x).mpr ⟨z,h⟩))

theorem forget_onto : Surjective (forget D) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L.N y
  exact ⟨liftRecord D (x,1),rfl⟩

theorem record_value {x : Seed} {z : FreeCentre} (u : (x,z) ∈ D.K) :
    liftRecord D (x,1) = liftRecord D (1,z⁻¹) := by
  have e : liftRecord D (x,1) * liftRecord D (1,z) = 1 := by
    rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]
    exact (QuotientGroup.eq_one_iff _).mpr u
  rw [eq_inv_of_mul_eq_one_left e,← map_inv]
  exact congrArg (liftRecord D) (Prod.ext inv_one rfl)

theorem central_record (z : FreeCentre) :
    liftRecord D (1,z) ∈ Subgroup.center (Extension D) := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨⟨x,w⟩,rfl⟩ := QuotientGroup.mk'_surjective D.K y
  change liftRecord D (x,w) * _ = _ * liftRecord D (x,w)
  rw [← map_mul,← map_mul,Prod.mk_mul_mk,Prod.mk_mul_mk,one_mul,mul_one,mul_comm z]

theorem central_forget : (forget D).ker ≤ Subgroup.center (Extension D) := by
  intro y hy
  obtain ⟨⟨x,w⟩,rfl⟩ := QuotientGroup.mk'_surjective D.K y
  have e : L.π x = 1 := MonoidHom.mem_ker.mp hy
  obtain ⟨z,hz⟩ := (D.domain x).mp ((QuotientGroup.eq_one_iff x).mp e)
  change liftRecord D (x,w) ∈ _
  rw [show (x,w) = (x,1)*(1,w) by simp, map_mul,record_value D hz]
  exact mul_mem (central_record ..) (central_record ..)

end
end IU1077.Cap.Filling
