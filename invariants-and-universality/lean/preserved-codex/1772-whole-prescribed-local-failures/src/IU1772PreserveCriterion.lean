import IU1772PreserveSpot
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem reduces (B : GroundZF M) (h : Hyp M D L) (c : Capacity M n t e)
    (nt : Next M n t) (te : Next M t e)
    (f : Fits M e P.carrier) (cl : ClosedAt P n) (cc : ChainCondition P e) (g : Generic P G) :
    Preserves M (extension P G) ↔ Regular (extension P G) t := by
  have W := ground_space P B
  have A := generic_space B g
  have s := ground_subset_extension P (B.basic.checkFragment P) g
  have tm := c.lower.tm
  have em := c.upper.tm
  constructor
  · intro k
    exact ⟨(k.1 _ tm).mp nt.2.1,k.2 _ tm nt.2.1.1 _ tm c.lower.rt.2⟩
  intro rt
  obtain ⟨q,rn,re,_⟩ := ends B c f cl cc g
  refine ⟨?_,?_⟩
  · intro r m
    refine ⟨?_,ground_initial_of_initial P B g⟩
    intro i
    rcases cases_site nt te i with l|rfl|rfl|l
    · exact small_initial W c q rn i l
    · exact rt.1
    · exact re.1
    exact large_initial B h c f g m i l
  intro r m o d dm a
  rcases cases_site nt te (cof_initial W m dm a) with l|rfl|rfl|l
  · exact same_cof s (fun _ i => q _ (l i)) m a
  · obtain ⟨x,k,_⟩ := c.lower.room
    exact transfer_cof W A s m o tm a rt nt.1 k
  · exact transfer_cof W A s m o em a re te.1 nt.1
  exact large_cof B h c f g m dm a l

theorem forbidden_iff (B : GroundZF M) (h : Hyp M D L) (c : Capacity M n t e)
    (nt : Next M n t) (te : Next M t e)
    (f : Fits M e P.carrier) (cl : ClosedAt P n) (cc : ChainCondition P e) (g : Generic P G) :
    (¬ Forbidden B P G) ↔ Regular (extension P G) t :=
  (preservation_iff B g).symm.trans (reduces B h c nt te f cl cc g)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
end
