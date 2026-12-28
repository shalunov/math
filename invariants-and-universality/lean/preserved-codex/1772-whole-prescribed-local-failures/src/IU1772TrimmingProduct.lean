import IU1772TrimmingSmall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d

theorem degree_bound (dr : Drawing N r D X H R) (up : copy b x s i ∈ P)
    (l : pair n x ∈ R) (sub : ∀ y ∈ s, ∃ z, pair z y ∈ R) :
    Below N (payload P E (copy b x s i)) (payload r D n) := by
  obtain ⟨bb,_,_,_,⟨v,vr,p⟩,c,_,cut,_⟩ := metadata d up
  by_cases vc : v ∈ c
  · exact low_actual d dr up p cut vc l sub
  obtain ⟨iv,_,g⟩ := dr.exactDegree _ _ _ _ l p
  have vm := d.space.down d.rm vr
  have nm := d.space.down d.rm (pair_mem_prod.mp (dr.map.1.1.1 l)).1
  refine compose_injections d.space (neighbor_mem d up) vm (payload_mem' d.space d.rm dr.dm nm) ?_ g
  by_cases vb : v ∈ b
  · exact medium d up p vb cut vc
  have br := (mem_sep.mp bb).1
  have bv : b ⊆ v := by
    have o := d.sing.1.1.1
    rcases o.2.2 _ br _ vr with h|h|h
    · exact o.2.1 _ vr _ h
    · subst b
      exact fun _ t => t
    exact (vb h).elim
  have tv := bv (sides d.toAtlas cut).1.tc
  exact upper d up p vr ⟨iv,fun f => d.inf.2 ⟨d.inf.1.1,f.2.2 _ tv,
    fun _ u => f.2.2 _ (iv.1.1 _ tv _ u)⟩⟩ bv (fun _ t => t)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
end
