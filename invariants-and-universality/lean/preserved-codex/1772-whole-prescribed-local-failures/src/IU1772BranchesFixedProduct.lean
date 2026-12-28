import IU1772BranchesFixedAcyclic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem tree_minima (d : LimitBase N r O) (sq : Squares N r) (fx : Fixed N r)
    (sm : s ∈ N) (rs : Next N r s) (power : PowerSize N r s) :
    Minimum N .forest r s ∧ Minimum N .valency r s := by
  have a : Hard N .forest r := by
    intro H hm _
    obtain ⟨C,F,t⟩ := choose_palette d sq fx hm
    exact tree_witness t
  have b : Hard N .valency r := by
    intro H hm k
    obtain ⟨X,xm,D,dm,q,no⟩ := a H hm k
    exact ⟨_,xm,_,dm,(show ForestGraph N r X D from q).1,no⟩
  exact ⟨(maximum_iff d sm rs power _).mpr (family_escape d _ (.inr (.inr rfl)) a),
    (maximum_iff d sm rs power _).mpr (family_escape d _ (.inr (.inl rfl)) b)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
end
