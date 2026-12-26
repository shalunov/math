import IU1635Script
/-! Bookkeeping uses only the ambient syntax and the hypotheses
of the printed lemma. No extension, gate or station occurs in it. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
abbrev Bank (θ ν : Cardinal.{u}) :=
  Stage (succ ν) → Stage (succ ν) →
    {S : Set (Prep θ ν × Data θ ν) // #S ≤ succ ν}

def Lists (f : T → Bank θ ν) : Prop :=
  ∀ (K : Bank θ ν) (b : T), ∃ i, b < i ∧ f i = K

theorem book (h : Hyp (succ ν) θ ν) : ∃ f : T → Bank θ ν, Lists f := by
  classical
  have hv := (mk_ord_toType (succ ν)).le
  have hb : #(Bank θ ν) ≤ θ :=
    arrow_bound h hv (arrow_bound h hv (h.smallSets (prod_bound h.big (prep_size h).le
      (data_bound h))))
  let : Nonempty T := ⟨Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr (aleph0_pos.trans_le h.big)⟩⟩
  let : Nonempty (Bank θ ν) := ⟨fun _ _ => ⟨∅,
    (mk_eq_zero_iff.mpr ⟨fun z => z.property⟩).trans_le zero_le⟩⟩
  obtain ⟨f,hf⟩ := list_of_bound (prod_bound h.big hb (mk_ord_toType θ).le)
  refine ⟨fun i => (f i).1,fun K b => ?_⟩
  let : NoMaxOrder T := Cardinal.noMaxOrder h.big
  obtain ⟨c,hc⟩ := exists_gt b
  by_contra! hn
  have hh (t : T) : ∃ i : Iio c, (f i.val).2 = t := by
    obtain ⟨i,hi⟩ := hf (K,t)
    have hib : i ≤ b := le_of_not_gt fun hbi => hn i hbi (congrArg Prod.fst hi)
    exact ⟨⟨i,hib.trans_lt hc⟩,congrArg Prod.snd hi⟩
  exact (DeltaCount.stage_initial_small c).not_ge
    ((mk_ord_toType θ).symm.trans_le (mk_le_of_surjective (f := fun i : Iio c => (f i.val).2) hh))

theorem bounded (h : Hyp (succ ν) θ ν) (K : Bank θ ν) :
    ∃ b : T, ∀ x y, ∀ d ∈ (K x y).val, ∀ z ∈ d.2.entries, z.1 ≤ b := by
  have hc : succ ν < Order.cof T := by
    rw [cof_toType]
    exact lt_of_not_ge fun hn => (lt_power_cof_ord h.big).not_ge
      ((power_le_power_left (aleph0_pos.trans_le h.big).ne' hn).trans_eq h.power)
  let U (x y : V) (d : (K x y).val) := Prod.fst '' d.val.2.entries
  let S : Set T := ⋃ x, ⋃ y, ⋃ d, U x y d
  have hs : #S < Order.cof T := (union_bound h.omega (mk_ord_toType _).le fun x =>
    union_bound h.omega (mk_ord_toType _).le fun y =>
      union_bound h.omega (K x y).property fun d =>
        mk_image_le.trans (d.val.2.small.le.trans h.nu.le)).trans_lt hc
  obtain ⟨b,hb⟩ : BddAbove S := BddAbove.of_not_isCofinal fun hh => hs.not_ge (cof_le hh)
  exact ⟨b,fun x y d hd z hz => hb (mem_iUnion.mpr ⟨x,mem_iUnion.mpr
    ⟨y,mem_iUnion.mpr ⟨⟨d,hd⟩,mem_image_of_mem _ hz⟩⟩⟩)⟩

namespace Script
variable (s : Script g)

def Follows (f : T → Bank θ ν) : Prop :=
  ∀ (i : T) (x y : V), x < y → s.bit i x y =
    ⨆ p : {p : g.Before i // p.val ∈ (f i x y).val}, condition p.val

theorem scheduled (h : Hyp (succ ν) θ ν) {f : T → Bank θ ν}
    (hf : Lists f) (hr : s.Follows f) : s.Scheduled := by
  intro K hk
  let U : Bank θ ν := fun x y => ⟨K x y,hk x y⟩
  obtain ⟨b,hb⟩ := bounded h U
  obtain ⟨i,hi,he⟩ := hf U b
  refine ⟨i,fun x y d hd z hz => (hb x y d hd z hz).trans_lt hi,?_⟩
  intro x y hx
  have hh := hr i x y hx
  rw [he] at hh
  exact hh

end Script
end Gates
end IU1635
