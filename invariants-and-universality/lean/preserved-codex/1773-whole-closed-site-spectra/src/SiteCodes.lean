import SiteLadders
import IU1772Cardinals

/-! Index labels use the public ordinal code. No assumption of cardinal
correctness is made about the supplied transitive set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace ClosedSites.Model
open ZFSet Set Order IUActualGroundForcing MixedBV.Ground
open scoped Classical
variable {δ : Ordinal.{u}}


theorem ord_unique {a b : Ordinal.{u}} (h : ord a = ord b) : a = b :=
  EastonBV.ordPreset_inj (ZFSet.exact h)

theorem order_code {a b : Ordinal.{u}} : ord a ∈ ord b ↔ a < b := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := (Stage.ordinal_elements b _).mp h
    exact (ord_unique (show ord a = ord (position i) from e)).trans_lt (position_bound i)
  · exact fun h => ZFSet.mk_mem_iff.mpr (EastonBV.ordPreset_mem_of_lt h)

theorem element {z : ZFSet.{u}} (h : z ∈ ord δ) : ∃ a < δ, z = ord a := by
  obtain ⟨j,e⟩ := (Stage.ordinal_elements δ _).mp h
  exact ⟨position j,position_bound j,e⟩

def siteSet (S : Set δ.ToType) : ZFSet.{u} :=
  ZFSet.range fun i : S => ord (position i.val)

def closedSet (C : Set (Iic δ)) : ZFSet.{u} :=
  ZFSet.range fun i : C => ord i.val.val

theorem site_element {S : Set δ.ToType} {z : ZFSet.{u}} :
    z ∈ siteSet S ↔ ∃ j ∈ S, ord (position j) = z :=
  ⟨fun h => by
    obtain ⟨i,e⟩ := ZFSet.mem_range.mp h
    exact ⟨i.val,i.property,e⟩,
   fun ⟨i,hi,e⟩ => ZFSet.mem_range.mpr ⟨⟨i,hi⟩,e⟩⟩

theorem sites_inside (S : Set δ.ToType) : siteSet S ⊆ ord δ := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := site_element.mp hz
  exact order_code.mpr (position_bound i)

theorem site_decode (S : Set δ.ToType) (j : δ.ToType) :
    ord (position j) ∈ siteSet S ↔ j ∈ S := by
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := site_element.mp h
    exact (position_mono.injective (ord_unique e)) ▸ hk
  · exact fun h => site_element.mpr ⟨j,h,rfl⟩

theorem set_decode (C : Set (Iic δ)) (i : Iic δ) :
    ord i.val ∈ closedSet C ↔ i ∈ C := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := ZFSet.mem_range.mp h
    obtain rfl : j.val = i := Subtype.ext (ord_unique e)
    exact j.property
  · exact fun h => ZFSet.mem_range.mpr ⟨⟨i,h⟩,rfl⟩

theorem every_subset {s : ZFSet.{u}} (hs : s ⊆ ord δ) :
    siteSet {j : δ.ToType | ord (position j) ∈ s} = s := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := site_element.mp h
    exact hj
  · intro h
    obtain ⟨i,hi,rfl⟩ := element (hs h)
    obtain ⟨j,rfl⟩ := coordinate hi
    exact (site_decode _ j).mpr h

def through (D : ZFSet.{u}) := D ∪ ({D} : ZFSet)

theorem through_iff {x : ZFSet.{u}} :
    x ∈ through (ord δ) ↔ ∃ i : Iic δ, x = ord i.val := by
  rw [through,ZFSet.mem_union,ZFSet.mem_singleton]
  constructor
  · rintro (h|rfl)
    · obtain ⟨i,hi,rfl⟩ := element h
      exact ⟨⟨i,hi.le⟩,rfl⟩
    · exact ⟨⟨δ,mem_Iic.mpr le_rfl⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    rcases (show i.val ≤ δ from i.property).eq_or_lt with e|lt
    · exact .inr (congrArg ord e)
    · exact .inl (order_code.mpr lt)

/-- The internal strict accumulation formula for the selected sites. -/
def Approaches (s x : ZFSet.{u}) : Prop :=
  (∃ b ∈ x, b = b) ∧ ∀ b ∈ x, ∃ j ∈ x, j ∈ s ∧ b ∈ j

theorem approaches_iff (S : Set δ.ToType) (i : Iic δ) :
    Approaches (siteSet S) (ord i.val) ↔ i ∈ accumulation S := by
  constructor
  · rintro ⟨⟨b,hb,_⟩,h⟩
    obtain ⟨a,ha,_⟩ := element hb
    refine reaches_iff.mpr ⟨bot_le.trans_lt ha,fun x hx => ?_⟩
    obtain ⟨j,hj,js,k⟩ := h _ (order_code.mpr hx)
    obtain ⟨p,ps,rfl⟩ := site_element.mp js
    exact ⟨_,⟨p,ps,rfl⟩,order_code.mp k,order_code.mp hj⟩
  · intro h
    obtain ⟨p,hcof⟩ := reaches_iff.mp h
    refine ⟨⟨_,order_code.mpr p,rfl⟩,?_⟩
    intro x hx
    obtain ⟨b,hb,rfl⟩ := element hx
    obtain ⟨_,⟨j,hj,rfl⟩,u,v⟩ := hcof b hb
    exact ⟨_,order_code.mpr v,(site_decode _ _).mpr hj,order_code.mpr u⟩

/-- The one set of sequences needed by the inverse, stored as a set of
ranges. It is enough for this collection to be in M. -/
def bundle {C : Set (Iic δ)} (F : System C) : ZFSet.{u} :=
  ZFSet.range fun p : Tip C => ZFSet.range fun n => ord ((F p).atN n)

theorem rung_iff {C : Set (Iic δ)} (F : System C) (x : ZFSet.{u}) :
    x ∈ siteSet (unionSites F) ↔ x ∈ ord δ ∧ ∃ r ∈ bundle F, x ∈ r := by
  constructor
  · intro h
    refine ⟨sites_inside _ h,?_⟩
    obtain ⟨j,⟨p,n,e⟩,rfl⟩ := site_element.mp h
    exact ⟨_,ZFSet.mem_range.mpr ⟨p,rfl⟩,ZFSet.mem_range.mpr ⟨n,congrArg ord e.symm⟩⟩
  · rintro ⟨h,r,hr,hx⟩
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hr
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨j,e⟩ := coordinate (order_code.mp h)
    exact site_element.mpr ⟨j,⟨p,n,e⟩,congrArg ord e⟩

end ClosedSites.Model
end
