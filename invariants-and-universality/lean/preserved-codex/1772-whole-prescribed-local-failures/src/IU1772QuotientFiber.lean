import IU1772PreserveSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (P Q : InternalForcing M)

def fiber (F : ZFSet.{u}) (G : Set P.Conditions) :=
  ZFSet.sep (fun q => ∃ p ∈ G, pair q p.val ∈ F) Q.carrier

theorem fiber_mem (B : GroundZF M) (fm : F ∈ M) {G : Set P.Conditions}
    (g : Generic P G) : fiber P Q F G ∈ extension P G := by
  have W := generic_space B g
  have m := ground_subset_extension P (B.basic.checkFragment P) g
  have u := filterSet_mem_extension P (B.basic.checkFragment P) g
  have v := two u (m fm)
  have a := sep_mem W (m Q.carrier_mem) v _
    (Test.someIn W (parameter v 0) (Test.edge W input.up Slot.new (parameter v 1).up))
  suffices fiber P Q F G = ZFSet.sep (fun q => ∃ p ∈ filterSet P G, pair q p ∈ F) Q.carrier by
    rw [this]
    exact a
  apply ZFSet.ext
  intro q
  rw [fiber,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,h,w⟩
    exact ⟨_,(mem_filterSet P G p).mpr h,w⟩
  rintro ⟨p,h,w⟩
  obtain ⟨⟨s,k⟩,rfl⟩ := mem_range.mp h
  exact ⟨_,k,w⟩

variable (B : GroundZF M) (fm : F ∈ M) {G : Set P.Conditions} (g : Generic P G)

def slice : InternalForcing (extension P G) := by
  have W := generic_space B g
  have fm' := fiber_mem P Q B fm g
  have m := ground_subset_extension P (B.basic.checkFragment P) g
  have v := two (m Q.order_mem) fm'
  refine internal W fm' (fun p q => pair p q ∈ Q.orderCode)
    (relation W fm' fm' v _ (Test.edge W Slot.new.up Slot.new (parameter v 0).up.up))
    (fun x h => Q.refl ⟨x,(mem_sep.mp h).1⟩) ?_
  exact fun x hx y hy z hz e k => Q.trans (p := ⟨x,(mem_sep.mp hx).1⟩)
    (q := ⟨y,(mem_sep.mp hy).1⟩) (r := ⟨z,(mem_sep.mp hz).1⟩) e k

local notation "D₀" => slice P Q B fm g

theorem member {x} : x ∈ (D₀).carrier ↔ x ∈ Q.carrier ∧ ∃ p ∈ G, pair x p.val ∈ F := by
  change x ∈ fiber P Q F G ↔ _
  exact mem_sep

def back (p : (D₀).Conditions) : Q.Conditions := ⟨p.val,((member P Q B fm g).mp p.property).1⟩

def rest (H : Set Q.Conditions) : Set (D₀).Conditions :=
  {p | back P Q B fm g p ∈ H}

theorem order {p q : (D₀).Conditions} :
    (D₀).le p q ↔ Q.le (back P Q B fm g p) (back P Q B fm g q) :=
  by
    change pair p.val q.val ∈ pairSep (fun x y => pair x y ∈ Q.orderCode) (D₀).carrier (D₀).carrier ↔ pair p.val q.val ∈ Q.orderCode
    rw [rel_pair,and_iff_right p.property,and_iff_right q.property]
end MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
end
