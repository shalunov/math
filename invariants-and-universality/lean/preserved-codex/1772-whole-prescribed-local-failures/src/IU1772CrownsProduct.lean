import IU1772CrownsValues
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d
variable (dr : Drawing N r D X H R)
include dr
variable (ha : Lists N r O k Δ T D X R Y Z)
include ha

theorem list_compatible (cut : CutAt N r k Δ T b c)
    (f : pair x u ∈ R) (g : pair y z ∈ R) (p : Info N u b v)
    (e : pair x y ∈ D) (s₀ : pair x s ∈ Z) (q₀ : pair y q ∈ Z) (vc : v ∈ c) :
    z ∈ s ∧ (Active N X R b c y → s = q) := by
  have zX := (pair_mem_prod.mp (dr.map.1.1.1 g)).2
  have l := ((list_value dr ha f p cut s₀).resolve_right (fun h => h.1 vc)).2
  subst s
  refine ⟨collect_iff.mpr ⟨zX,_,rim_contains d dr e,g⟩,?_⟩
  intro h
  obtain ⟨z',_,l,w,wc,i⟩ := id h
  have eq := single_value dr.map.1.1 l g
  subst z'
  have j := ((list_value dr ha g i cut q₀).resolve_right (fun u => u.1 wc)).2
  have a : Active N X R b c x :=
    ⟨_,(pair_mem_prod.mp (dr.map.1.1.1 f)).2,f,_,vc,p⟩
  rw [j,halo,halo,rim_agree d dr e a h]

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
end
