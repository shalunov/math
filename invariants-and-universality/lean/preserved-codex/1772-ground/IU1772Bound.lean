import IU1772Represent
/-! Ambient size obstruction for a transitive set extension. Even the
specified separated subsets at a single exceptional site cannot all
be represented at a supplied generic point under the given GCH. -/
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
open Cardinal Order

omit [Preorder P] in
theorem ordinal_elements (a : Ordinal.{u}) (z : ZFSet.{u}) :
    z ∈ ZFSet.mk (ordPreset a) ↔ ∃ i, z = ZFSet.mk (ordLabel a i) := by
  have e : ordPreset a = .mk a.ToType (ordLabel a) := by rw [ordPreset]; rfl
  rw [e,mk_mem]

def bits (a : Ordinal.{u}) (X : ZFSet.{u}) : Set a.ToType := {i | ZFSet.mk (ordLabel a i) ∈ X}

omit [Preorder P] in
theorem bits_inj (a : Ordinal.{u}) (hx : X ⊆ ZFSet.mk (ordPreset a))
    (hy : Y ⊆ ZFSet.mk (ordPreset a)) (e : bits a X = bits a Y) : X = Y := by
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := (ordinal_elements a z).mp (hx h)
    exact (Set.ext_iff.mp e i).mp h
  · intro h
    obtain ⟨i,rfl⟩ := (ordinal_elements a z).mp (hy h)
    exact (Set.ext_iff.mp e i).mpr h

include hM in
theorem separated_bound {ν η : Cardinal.{u}}
    (hv : ZFSet.mk (ordPreset ν.ord) ∈ S.M)
    (E : η.ord.ToType → N) (live : ∀ i, LocalName hG (E i))
    (pow : ∀ i, mem (E i) (MixedNames.powerName ν.ord) = ⊤)
    (sep : ∀ i j, i ≠ j → beq (E i) (E j) = ⊥) :
    η ≤ (2 : Cardinal) ^ ν := by
  unfold LocalName at live
  choose U hu using live
  have sub (i) : U i ⊆ ZFSet.mk (ordPreset ν.ord) :=
    power_sound hM hG (hu i) _ hv ((pow i).symm ▸ (S.generic hG).point.top)
  have inj : Function.Injective (fun i => bits ν.ord (U i)) := by
    intro i j e
    have eq := bits_inj ν.ord (sub i) (sub j) e
    have h := (rep_eq hM hG (hu i) (hu j)).mp eq
    by_contra ne
    rw [sep i j ne] at h
    exact (S.generic hG).point.proper h
  have card := mk_le_of_injective inj
  rwa [mk_set,mk_ord_toType,mk_ord_toType] at card

include hM in
theorem missing_at_site {ν : Cardinal.{u}} (gch : (2 : Cardinal) ^ ν = succ ν)
    (hv : ZFSet.mk (ordPreset ν.ord) ∈ S.M)
    (hs : MixedNames.Separated P ν.ord.ToType (succ (succ ν))) :
    ∃ E : (succ (succ ν)).ord.ToType → N,
      (∀ i, mem (E i) (MixedNames.powerName ν.ord) = ⊤) ∧
      (∀ i j, i ≠ j → beq (E i) (E j) = ⊥) ∧
      ∃ i, ¬ LocalName hG (E i) ∧ S.encode (E i) ∉ S.M := by
  obtain ⟨E,pow,sep⟩ := hs.actual_family
  have no : ¬ ∀ i, LocalName hG (E i) := by
    intro all
    exact (lt_succ (succ ν)).not_ge
      ((separated_bound hM hG hv E all pow sep).trans_eq gch)
  obtain ⟨i,bad⟩ := not_forall.mp no
  exact ⟨E,pow,sep,i,bad,fun e => bad ⟨_,rep_of_code hG e⟩⟩

/-- The original two-valued interface takes *every* W-name.
No set-sized model in this universe can have such a carrier. -/
theorem no_small_model {w : Internal.Point P} (A : Internal.Model w) :
    ¬ Small.{u} A.Obj := by
  intro sm
  let f (z : ZFSet.{u}) := A.eval (check z.out)
  have inj : Function.Injective f := by
    intro z t eq
    have e := (A.eq _ _).mp eq
    rw [check_beq] at e
    split at e
    next h =>
      exact (ZFSet.mk_out z).symm.trans ((ZFSet.sound h).trans (ZFSet.mk_out t))
    next => exact (w.proper e).elim
  let : Small.{u} ZFSet.{u} := small_of_injective inj
  let R : ZFSet.{u} := ZFSet.range (fun z : ZFSet.{u} => z)
  exact ZFSet.mem_irrefl R (ZFSet.mem_range_self R)

theorem no_extension_model {w : Internal.Point P} (A : Internal.Model w)
    (G : Set S.forcing.Conditions) :
    ¬ Nonempty (A.Obj ≃ ↥(extension S.forcing G)) := by
  rintro ⟨e⟩
  exact no_small_model A (small_of_injective e.injective)
end Stage
end MixedBV.Ground
end
