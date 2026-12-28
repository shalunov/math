import IU1772CrownsWeb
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

omit dr in
theorem reach_active (a : Active N X R b c x) (h : y ∈ cluster N r O D X R b c x) :
    Active N X R b c y :=
  ((meets_iff d.space d.digits d.rm).mp (patch_iff.mp h).2).2.2
    (Active N X R b c) a (fun _ _ _ _ _ e => (rel_pair.mp e).2.2.2.2)

omit d in
theorem active_degree (a : Active N X R b c x) :
    SmallIn N c (payload r D x) := by
  obtain ⟨_,_,f,v,vc,p⟩ := a
  obtain ⟨i,l,_⟩ := dr.exactDegree _ _ _ _ f p
  exact ⟨_,vc,i.1,l⟩

theorem rim_small (u : OpenBand N r O t k c) (bm : b ∈ N)
    (a : Active N X R b c x) : SmallIn N c (rim N r O D X R b c x) := by
  have W := d.space
  obtain ⟨_,_,f,_⟩ := id a
  have xr := (pair_mem_prod.mp (dr.map.1.1.1 f)).1
  have m := web_mem W d.rm dr.dm d.cv.xm dr.rm bm (cmem u)
  have sm : SmallIn N c (cluster N r O D X R b c x) := by
    refine small_patch u m xr ?_
    intro y h
    have ym := W.down d.rm (patch_iff.mp h).1
    refine small_sub W (cmem u) (active_degree dr (reach_active d a h))
      (payload_mem' W d.rm m ym) ?_
    intro z g
    obtain ⟨zr,e⟩ := payload_iff.mp g
    exact payload_iff.mpr ⟨zr,(rel_pair.mp e).2.2.1⟩
  exact sum_rows u (cluster_mem d dr bm (cmem u) (W.down d.rm xr)) sm d.rm dr.dm
    (fun _ h => active_degree dr (reach_active d a h))

theorem rim_stage (a : Active N X R b c x) (cb : c ⊆ b)
    (l : y ∈ rim N r O D X R b c x) (m : pair y z ∈ R) (q : Info N z j w) :
    j ⊆ b ∧ (j ≠ b → w ∉ j) := by
  obtain ⟨yr,u,h,e⟩ := collect_iff.mp l
  obtain ⟨s,sx,p,v,vc,g⟩ := reach_active d a h
  have ur := (pair_mem_prod.mp (dr.map.1.1.1 p)).1
  have zx := (pair_mem_prod.mp (dr.map.1.1.1 m)).2
  have adj := (dr.map.2 _ ur _ yr _ sx _ zx p m).mp e
  have o := d.sing.1.1.1
  have br : b ∈ r := by
    obtain ⟨b',i,_,_,g'⟩ := d.cv.total _ sx
    exact (info_unique g' g).1 ▸ (mem_sep.mp i).1
  have jr : j ∈ r := by
    obtain ⟨j',i,_,_,q'⟩ := d.cv.total _ zx
    exact (info_unique q' q).1 ▸ (mem_sep.mp i).1
  rcases o.2.2 _ jr _ br with k|k|k
  · refine ⟨o.2.1 _ br _ k,fun _ l => ?_⟩
    have r := d.cv.charge _ _ _ _ _ _ q g (((d.cv.simple.2 _ sx).2 _ zx).mp adj) k
    have ww := r (o.2.1 _ br _ k _ l)
    exact mem_asymm ww ww
  · subst j
    exact ⟨fun _ h => h,fun h => (h rfl).elim⟩
  have vv := d.cv.charge _ _ _ _ _ _ g q adj k (o.2.1 _ jr _ k _ (cb vc))
  exact (mem_asymm vv vv).elim

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
end
