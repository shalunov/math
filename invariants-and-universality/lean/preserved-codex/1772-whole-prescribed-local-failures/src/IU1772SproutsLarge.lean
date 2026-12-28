import IU1772SproutsSiblings
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (d : Stock N r O t k Y Z) (mkp : Marking N r O t D F P U A H K)
include mkp
include d

theorem high_only (xr : x ∈ r) (lt : ¬ Light N r D t x) (a : pair x s ∈ H) :
    ∃ b ∈ r, Infinite N b ∧ k ⊆ b ∧ Below N b (payload r D x) ∧
      ∀ m z, Permit N r k s m z → m ∈ b := by
  obtain ⟨f,_,c,i,_,l,rfl⟩ := mkp.read _ _ a
  obtain ⟨b,br,g,w⟩ := mkp.nums.entries _ xr
  have j := (is_light d.toCut mkp.nums br w (count_entry d.space mkp.nums w) mkp.dm xr)
  have tb : t ∈ b := Classical.byContradiction fun h => lt (j.mpr h)
  have h := high_state d mkp c l w xr br tb
  refine ⟨_,br,h.1,fun _ v => h.2.1 _ v,(mkp.nums.value _ _ _ w).2.1,?_⟩
  intro m z e
  rcases permit_read e with ⟨rfl,_⟩|⟨b',br',g',u⟩
  · exact h.2.1 _ (empty_in d)
  exact h.2.2.2 _ br' g'.2.2.1 ▸ u

end MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
end
