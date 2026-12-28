import IU1772TicketsMinimum
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem limit_base {P : InternalForcing M} {G : Set P.Conditions}
    (B : GroundZF M) (z : CollectionZF M) (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (g : Generic P G) (pr : Preserves M (extension P G)) (ac : Indexing (extension P G))
    (sch : SingularLaw (extension P G)) (rm : r ∈ extension P G) (sg : Singular (extension P G) r) :
    LimitBase (extension P G) r O := by
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have rg := no_new_ordinals (height P B z) rm sg.1.1.1
  have ig : Infinite M r := ⟨(pr.1 _ rg).mpr sg.1.1,sg.1.2⟩
  exact ⟨generic_space B g,ac,rm,sg,(sch _ rm sg).1,
    lift_injection sub (infinite_square (ground_space P B) h om o rg ig),sub om,o⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end
