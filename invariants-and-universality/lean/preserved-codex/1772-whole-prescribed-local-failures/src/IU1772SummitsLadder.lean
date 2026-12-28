import IU1772SummitsCommon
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

theorem guest_exists (d : Canopy.Atlas N r O t k Δ T U I) :
    ∃ X ∈ N, ∃ D ∈ N, BipGuest N r X D := by
  have W := d.space
  obtain ⟨C,cr,_,⟨g,gm,co⟩,_⟩ := d.sing.2
  have cm := W.down d.rm cr
  let Q (c b : ZFSet.{u}) := Infinite N b ∧ ∃ a ∈ b, pair c a ∈ g
  let v := two gm gm
  have m : pairSep Q C r ∈ N := relation W cm d.rm v _
    (Test.and (Test.Infinite W Slot.new) (Test.someIn W Slot.new
      (Test.edge W Slot.new.up.up Slot.new (parameter v 0).up.up.up)))
  have all (c) (hc : c ∈ C) : ∃ b ∈ r, Q c b := by
    obtain ⟨a,e,_⟩ := co.1.2 _ hc
    obtain ⟨b,br,ib,ab⟩ := greater d.toLimitBase d.successors (pair_mem_prod.mp (co.1.1 e)).2
    exact ⟨_,br,ib,_,ab,e⟩
  obtain ⟨F,fm,fn,z⟩ := internal_choice W d.ac cm d.rm m all
  have j : Palette N r O C ∅ F := by
    refine ⟨d.toLimitBase,cr,empty_mem W d.rm,fm,fn,fun _ _ e => (z _ _ e).1,?_⟩
    intro x xr
    obtain ⟨c,hc,a,_,k,xa⟩ := co.2 x xr
    obtain ⟨b,e,_⟩ := fn.2 c hc
    obtain ⟨ib,w,wb,p⟩ := z _ _ e
    have aw := (co.1.2 _ hc).unique k p
    refine ⟨_,hc,_,(pair_mem_prod.mp (fn.1 e)).2,e,?_,?_⟩
    · rw [← aw] at wb
      exact xa.elim (fun eq => eq.symm ▸ wb) (fun l => ib.1.1.1 _ wb _ l)
    intro hv
    obtain ⟨_,_,u,_⟩ := hv.2
    exact notMem_empty _ u
  obtain ⟨X,xm,D,dm,u,_⟩ := bipartite_witness j
  exact ⟨_,xm,_,dm,u⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
end
