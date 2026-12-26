import IU1772Encode
/-! The domain in a supplied-generic interpretation consists exactly
of names equivalent at the point to members of the given ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open EastonGround EastonBV EastonBV.Name
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Stage
variable (S : Stage P)
variable {S} {G : Set S.forcing.Conditions} {x y : Name (PosetRO P)} {X Y : ZFSet.{u}}
  (hM : ModelsGround S.M) (hG : Generic S.forcing G)
local notation "Ext" => extension S.forcing G

def Represents (x : N) (X : ZFSet.{u}) : Prop :=
  ∃ τ ∈ S.M, HereditaryName S.forcing τ ∧ (S.generic hG).point.sees (beq x (S.decode τ)) ∧
    val S.forcing G τ = X

def LocalName (x : N) : Prop := ∃ X, Represents hG x X

theorem rep_of_code (hc : S.encode x ∈ S.M) :
    Represents hG x (val S.forcing G (S.encode x)) := by
  refine ⟨_,hc,S.hereditary x,?_,rfl⟩
  rw [beq_symm,S.decode_encode]
  exact (S.generic hG).point.top

theorem rep_iff : X ∈ Ext ↔ ∃ x, Represents hG x X := by
  rw [mem_extension]
  constructor
  · rintro ⟨τ,ht,hn,rfl⟩
    refine ⟨S.decode τ,τ,ht,hn,?_,rfl⟩
    rw [beq_refl]
    exact (S.generic hG).point.top
  · rintro ⟨_,τ,ht,hn,_,rfl⟩
    exact ⟨τ,ht,hn,rfl⟩

theorem Represents.inside (hx : Represents hG x X) : X ∈ Ext :=
  (rep_iff hG).mpr ⟨x,hx⟩

include hM in
theorem rep_check (v : PSet.{u}) (hv : ZFSet.mk v ∈ S.M) :
    Represents hG (check v) (ZFSet.mk v) := by
  refine ⟨_,checkName_mem S.forcing (hM.checkFragment S.forcing) hv,
    hereditary_checkName S.forcing _,?_,val_checkName S.forcing G hG.nonempty _⟩
  rw [beq_symm,S.decode_check]
  exact (S.generic hG).point.top

theorem point_congr {a b : Name (PosetRO P)} (e : (S.generic hG).point.sees (beq x a))
    (f : (S.generic hG).point.sees (beq y b)) :
    ((S.generic hG).point.sees (beq x y) ↔ (S.generic hG).point.sees (beq a b)) ∧
    ((S.generic hG).point.sees (mem x y) ↔ (S.generic hG).point.sees (mem a b)) := by
  have ex := ((S.generic hG).point.model.eq _ _).mpr e
  have ey := ((S.generic hG).point.model.eq _ _).mpr f
  rw [← (S.generic hG).point.model.eq,← (S.generic hG).point.model.eq,← (S.generic hG).point.model.member,← (S.generic hG).point.model.member,ex,ey]
  exact ⟨Iff.rfl,Iff.rfl⟩

include hM in
theorem rep_eq (hx : Represents hG x X) (hy : Represents hG y Y) :
    X = Y ↔ (S.generic hG).point.sees (beq x y) := by
  obtain ⟨σ,hs,_,e,rfl⟩ := hx
  obtain ⟨τ,ht,_,f,rfl⟩ := hy
  exact (true_eq hM hG hs ht).trans (point_congr hG e f).1.symm

include hM in
theorem rep_mem (hx : Represents hG x X) (hy : Represents hG y Y) :
    X ∈ Y ↔ (S.generic hG).point.sees (mem x y) := by
  obtain ⟨σ,hs,_,e,rfl⟩ := hx
  obtain ⟨τ,ht,_,f,rfl⟩ := hy
  exact (true_mem hM hG hs ht).trans (point_congr hG e f).2.symm

include hM in
theorem rep_subset (hx : Represents hG x X) (hy : Represents hG y Y)
    (h : (S.generic hG).point.sees (sub x y)) : X ⊆ Y := by
  intro z hz
  have hX := Represents.inside hG hx
  obtain ⟨w,hw⟩ := (rep_iff hG).mp (extension_transitive S.forcing G hX hz)
  exact (rep_mem hM hG hw hy).mpr
    ((S.generic hG).point.up (mem_congr_set le_rfl) ((S.generic hG).point.meet h ((rep_mem hM hG hw hx).mp hz)))

theorem rep_congr (hx : Represents hG x X) (e : (S.generic hG).point.sees (beq y x)) :
    Represents hG y X := by
  obtain ⟨τ,ht,hn,h,rfl⟩ := hx
  exact ⟨τ,ht,hn,(S.generic hG).point.up (beq_trans _ _ _) ((S.generic hG).point.meet e h),rfl⟩

include hM in
theorem power_members (hx : Represents hG x X) (a : Ordinal.{u})
    (ha : ZFSet.mk (ordPreset a) ∈ S.M) :
    X ⊆ ZFSet.mk (ordPreset a) ↔
      ∀ y, LocalName hG y → (S.generic hG).point.sees (mem y x) → (S.generic hG).point.sees (mem y (check (ordPreset a))) := by
  have hy := rep_check hM hG _ ha
  constructor
  · rintro sub y ⟨Y,he⟩ e
    exact (rep_mem hM hG he hy).mp (sub ((rep_mem hM hG he hx).mpr e))
  · intro sub z hz
    obtain ⟨w,hw⟩ := (rep_iff hG).mp
      (extension_transitive S.forcing G (Represents.inside hG hx) hz)
    exact (rep_mem hM hG hw hy).mpr (sub w ⟨_,hw⟩ ((rep_mem hM hG hw hx).mp hz))

include hM in
theorem power_sound (hx : Represents hG x X) (a : Ordinal.{u})
    (ha : ZFSet.mk (ordPreset a) ∈ S.M) (h : (S.generic hG).point.sees (mem x (MixedNames.powerName a))) :
    X ⊆ ZFSet.mk (ordPreset a) := by
  rw [MixedNames.powerName_mem] at h
  exact rep_subset hM hG hx (rep_check hM hG _ ha) h

end Stage
end MixedBV.Ground
end
