import IU1772EventsChildren
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Events
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


theorem forest_host (d : Tree N r O t k Y Z I) :
    pool O r t Y Z ∈ N ∧ forest N r O t k Y Z I ∈ N ∧
      ForestGraph N r (pool O r t Y Z) (forest N r O t k Y Z I) := by
  have W := d.space
  have S := d.toStock
  have pm := pool_mem S
  have fm := forest_mem S d.im
  refine ⟨pm,fm,⟨⟨forest_simple,(pool_fits S).2⟩,?_⟩,forest_acyclic d⟩
  intro x hx
  have xm := W.down pm hx
  have cm := kids_mem d xm
  obtain ⟨b,br,ib,c⟩ := child_bound d hx
  have bm := W.down d.rm br
  have par : ∃ z ∈ N, ∀ y ∈ pool O r t Y Z, Arrow N r k I y x → y = z := by
    by_cases e : ∃ z ∈ pool O r t Y Z, Arrow N r k I z x
    · obtain ⟨z,h,o⟩ := e
      exact ⟨z,W.down pm h,fun _ _ g => only_parent d g o⟩
    exact ⟨x,xm,fun _ h g => (e ⟨_,h,g⟩).elim⟩
  obtain ⟨z,zm,h⟩ := par
  have m := payload_mem' W pm fm xm
  refine ⟨_,m,_,br,neighbors,restrict_below W m (insert_mem W zm cm) bm ?_
    (below_insert W d.om d.digits (d.ac _ bm) (digits_sub d.digits ib) cm c zm)⟩
  intro y u
  obtain ⟨yp,e⟩ := payload_iff.mp u
  exact mem_insert_iff.mpr ((rel_pair.mp e).2.2.symm.imp (h _ yp) fun g => mem_sep.mpr ⟨yp,g⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Events
end
