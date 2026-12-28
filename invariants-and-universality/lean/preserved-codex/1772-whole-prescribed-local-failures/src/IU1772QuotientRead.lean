import IU1772QuotientLift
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
variable (P Q : InternalForcing M) (B : GroundZF M) (fm : F ∈ M)
    {G : Set P.Conditions} (g : Generic P G) {H : Set Q.Conditions}
local notation "S₀" => slice P Q B fm g
local notation "Gs" => rest P Q B fm g H
theorem at_site (gen : Generic Q H) (proj : Projects P Q F H G)
    (rt : Regular (extension P G) t) (dn : D ∈ n) (h : Hyp M D L)
    (c : Capacity M n t e) (nt : Next M n t) (te : Next M t e)
    (f : Fits M e Q.carrier) (cl : ClosedAt Q n) (cc : ChainCondition Q e) :
    Generic P G ∧ Generic S₀ Gs ∧
    (∀ x, val S₀ Gs x = val Q H x) ∧ (∀ A ∈ M, Thin.Reads S₀ Gs (extension Q H) A) ∧
    (ChainCondition S₀ t → Preserves M (extension Q H) ∧ ¬ Forbidden B Q H) := by
  have W := ground_space P B
  obtain ⟨gu,l,r⟩ := factor P Q B fm g gen proj
  refine ⟨g,gu,l,r,?_⟩
  intro k
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have V₀ := generic_space B g
  have ht := c.lower.tm
  have it := high_index V₀ (sub ht) rt nt.1 dn
  have inf : Infinite (extension P G) t := by
    refine ⟨rt.1,?_⟩
    intro q
    obtain ⟨j,jt,u⟩ := q.2.1 ⟨_,nt.1,rfl⟩
    obtain ⟨s,st,m⟩ := larger V₀ (V₀.down (sub ht) nt.1) nt.1 dn (sub ht) rt jt
    rcases u.2.2 s st with a|a
    · exact mem_asymm m a
    subst s
    exact mem_asymm m m
  have ix := transfer_index V₀ sub it inf (indexed_below W (c.index W) f.1 f.2)
  have p := regular P Q B fm g gen proj rt ht nt.1 dn ix k
  have a := (reduces B h c nt te f cl cc gen).mpr p
  exact ⟨a,(preservation_iff B gen).mp a⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
end
