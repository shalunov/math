import IU1772SummitsLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming Fusion.Crowns
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

theorem universal_low (d : Canopy.Atlas N r O t k Δ T U I) :
    ∃ Y ∈ N, ∃ H ∈ N, LowGraph N r Y H ∧
      ∀ X ∈ N, ∀ D ∈ N, LowGraph N r X D → ∃ R ∈ N, SameDegree N X D Y H R := by
  obtain ⟨X,H,cv,all⟩ := Crossings.common_graph d
  obtain ⟨J,Y,P,E,b⟩ := Trimming.build d cv
  have W := d.space
  have pm := Trimming.pm b
  refine ⟨P,pm,E,Trimming.em b,Trimming.host b,?_⟩
  intro S sm D dm low
  obtain ⟨f,fm,inj⟩ := low.1.2
  have m := pad_mem W sm dm d.rm fm
  obtain ⟨R,dr⟩ := all _ m (padded_low d.toLimitBase sm dm low fm inj)
  obtain ⟨Z,ha⟩ := Crowns.lists b dr
  obtain ⟨L,lm,q⟩ := transfer b dr ha
  exact Palettes.via W sm d.rm pm fm lm (Padding.degree W sm dm d.rm fm inj) q

end MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
end
