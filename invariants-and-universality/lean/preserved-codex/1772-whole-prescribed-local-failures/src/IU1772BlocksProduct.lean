import IU1772BlocksSize
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem challenge_guest (d : Challenges N r O C F H A) :
    BipGuest N r (arena r C F) (ties r C F A) := by
  have W := d.space
  refine ⟨ties_simple d,count d,?_,⟨_,slice_mem W (empty_mem W d.rm) (nm d),?_,?_⟩,
    fun _ l _ k => three_paths (fun _ _ => reverse_link d) (fun _ u _ v => reach_two d u v)
      l k,?_⟩
  · intro x hx
    have pm := payload_mem' W (arena_mem d) (ties_mem d) (W.down (arena_mem d) hx)
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp hx
    obtain ⟨c,_,b,br,p,q⟩ := locate d hy
    exact ⟨_,pm,_,br,Padding.neighbors,bound d hi p q hy⟩
  · intro x h
    obtain ⟨z,hz,rfl⟩ := slice_iff.mp h
    exact pair_mem_prod.mpr ⟨b0,hz⟩
  · exact fun _ u _ v e => bip u v e
  have zr : num.{u} 0 ∈ r := digits_sub d.digits d.sing.1 (d.digits.mem 0)
  obtain ⟨c,hc,b,_,p,k⟩ := d.high _ zr
  obtain ⟨D,l⟩ := d.guests _ hc
  exact opposite (cell d p k) (fun e =>
    ((d.lost _ _ _ p l).1.2 _ k).1 ((same_cell d p l k k).mp e))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
end
