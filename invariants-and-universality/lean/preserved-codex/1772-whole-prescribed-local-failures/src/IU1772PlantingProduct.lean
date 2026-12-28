import IU1772PlantingDegree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (pl : Planted N r O t k Y Z I D F P U A H K E)
include pl

theorem planted_embedding :
    SameDegree N r D (Events.pool O r t Y Z) (forest N r O t k Y Z I) E := by
  have d := pl.host
  have W := d.space
  have pm := Events.pool_mem d.toStock
  have fm := forest_mem d.toStock d.im
  refine ⟨⟨injection pl,fun _ _ _ _ _ _ _ _ a b => edge_iff pl a b⟩,?_⟩
  intro x xr u up a
  have um := W.down pm up
  have bm := payload_mem' W d.rm pl.marks.dm (W.down d.rm xr)
  have cm := payload_mem' W pm fm um
  refine ⟨_,bm,_,cm,Padding.neighbors,Padding.neighbors,?_⟩
  by_cases l : Light N r D t x
  · have v := two pl.em bm
    have m := relation W cm bm v (fun z y => pair y z ∈ E)
      (Test.edge W Slot.new Slot.new.up (parameter v 0).up.up)
    refine thin_relation W cm (d.ac _ bm) m ?_
      (fun _ _ _ e g => single_value (fn pl) (rel_pair.mp e).2.2 (rel_pair.mp g).2.2)
    intro z h
    obtain ⟨zp,e⟩ := payload_iff.mp h
    have h' : ∃ y, pair y z ∈ E := by
      rcases (rel_pair.mp e).2.2 with w|w
      · exact exact_child pl a l zp w
      obtain ⟨y,k,_⟩ := Planting.up pl a w
      exact ⟨_,k⟩
    obtain ⟨y,k⟩ := h'
    have t := payload_iff.mpr ⟨(pair_mem_prod.mp (pl.sub k)).1,(edge_iff pl a k).mpr e⟩
    exact ⟨_,t,rel_pair.mpr ⟨h,t,k⟩⟩
  obtain ⟨b,br,ib,j,g⟩ := high_children pl a l
  have v := W.down d.rm br
  have m := kids_mem d um
  have par : ∃ z ∈ N, ∀ y ∈ Events.pool O r t Y Z, Arrow N r k I y u → y = z := by
    by_cases e : ∃ z ∈ Events.pool O r t Y Z, Arrow N r k I z u
    · obtain ⟨z,h,o⟩ := e
      exact ⟨z,W.down pm h,fun _ _ h => only_parent d h o⟩
    exact ⟨u,um,fun _ h o => (e ⟨_,h,o⟩).elim⟩
  obtain ⟨z,zm,h⟩ := par
  refine compose_injections W cm v bm (restrict_below W cm (insert_mem W zm m) v ?_
    (below_insert W d.om d.digits (d.ac _ v) (digits_sub d.digits ib) m g zm)) j
  intro y k
  obtain ⟨yp,e⟩ := payload_iff.mp k
  exact mem_insert_iff.mpr ((rel_pair.mp e).2.2.symm.imp (h _ yp) fun g => mem_sep.mpr ⟨yp,g⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
