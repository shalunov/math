import IU1772CrownsRead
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

def halo (N r O D X R b c x : ZFSet.{u}) :=
  collect X (rim N r O D X R b c x) R

theorem void_stock (W : Space N) (cm : c ∈ N) (h : OrdinalSet c) (tc : t ∈ c) :
    (∅ : ZFSet.{u}) ∈ Keys.stock N X b c := by
  have m := empty_mem W cm
  exact short_iff.mpr ⟨fun _ l => (notMem_empty _ l).elim,m,
    _,tc,h.sub tc,identity_below W m (fun _ l => (notMem_empty _ l).elim)⟩

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d
variable (dr : Drawing N r D X H R)
include dr

theorem halo_stock (cut : CutAt N r k Δ T b c) (a : Active N X R b c x) :
    halo N r O D X R b c x ∈ Keys.stock N X b c := by
  have W := d.space
  obtain ⟨db,dc,cb⟩ := sides d.toAtlas cut
  obtain ⟨_,_,p,_⟩ := id a
  have xr := (pair_mem_prod.mp (dr.map.1.1.1 p)).1
  have m := rim_mem d dr (cmem db) (cmem dc) (W.down d.rm xr)
  have s := rim_small d dr dc (cmem db) a
  have g := collect_mem W d.cv.xm m dr.rm
  refine short_iff.mpr ⟨?_,g,?_⟩
  · intro y l
    obtain ⟨yx,z,k,e⟩ := collect_iff.mp l
    obtain ⟨j,_,_,_,u⟩ := d.cv.total _ yx
    exact (info_stack u yx).mpr (rim_stage d dr a cb k e u).1
  obtain ⟨F,fm,h⟩ := flip W g m dr.rm
  have i : Below N (halo N r O D X R b c x) (rim N r O D X R b c x) := by
    refine thin_relation W g (d.ac _ m) fm ?_ ?_
    · intro y l
      obtain ⟨_,z,k,e⟩ := collect_iff.mp l
      exact ⟨z,k,(h _ _).mpr ⟨l,k,e⟩⟩
    intro y z t u v
    exact single_value dr.map.1.1 ((h _ _).mp u).2.2 ((h _ _).mp v).2.2
  obtain ⟨j,jc,oj,l⟩ := s
  exact ⟨_,jc,oj,compose_injections W g m (W.down (cmem dc) jc) i l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
end
