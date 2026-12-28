import IU1772SummitsAgree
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

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d
variable (dr : Drawing N r D X H R)
include dr
variable (ha : Lists N r O k Δ T D X R Y Z)
include ha

theorem seat_edge (a : copy b u s i ∈ P) (t : copy l z q j ∈ P)
    (k₁ : Seat N r O D X Y J R Z x (copy b u s i)) (k₂ : Seat N r O D X Y J R Z y (copy l z q j)) :
    pair x y ∈ D ↔ pair (copy b u s i) (copy l z q j) ∈ E := by
  obtain ⟨xa,xg,v,vr,p,hx⟩ := seat_read k₁
  obtain ⟨ys,yg,w,wr,g,hy⟩ := seat_read k₂
  obtain ⟨xr,ux⟩ := pair_mem_prod.mp (dr.map.1.1.1 xa)
  obtain ⟨yr,zx⟩ := pair_mem_prod.mp (dr.map.1.1.1 ys)
  have h := dr.map.2 _ xr _ yr _ ux _ zx xa ys
  obtain ⟨_,_,cut⟩ := cuts d.toAtlas (metadata d a).1
  obtain ⟨_,_,cut'⟩ := cuts d.toAtlas (metadata d t).1
  rw [neighbors_iff d a t]
  exact ⟨fun e => ⟨h.mp e,_,vr,_,wr,p,g,allows d dr ha cut xa ys xg yg p g hx hy e,
    allows d dr ha cut' ys xa yg xg g p hy hx (((dr.simple.2 _ xr).2 _ yr).mp e)⟩,
    fun e => h.mpr e.1⟩

theorem transfer : ∃ F ∈ N, SameDegree N r D P E F := by
  obtain ⟨F,m,f,u⟩ := internal_choice d.space d.ac d.rm (pm d) (seat_mem d dr ha)
    (fun _ h => seat_exists d dr ha h)
  refine ⟨_,m,⟨⟨f,?_⟩,?_⟩,?_⟩
  · intro x y v a g
    obtain ⟨_,_,_,_,rfl⟩ := unpack_copy d (pair_mem_prod.mp (f.1 a)).2
    exact dr.map.1.2 _ _ _ (seat_read (u _ _ a)).1 (seat_read (u _ _ g)).1
  · intro x _ y _ v h w l a g
    obtain ⟨_,_,_,_,rfl⟩ := unpack_copy d h
    obtain ⟨_,_,_,_,rfl⟩ := unpack_copy d l
    exact seat_edge d dr ha h l (u _ _ a) (u _ _ g)
  intro x xr v h a
  obtain ⟨_,_,_,_,rfl⟩ := unpack_copy d h
  obtain ⟨l,k,_⟩ := seat_read (u _ _ a)
  exact ⟨_,payload_mem' d.space d.rm dr.dm (d.space.down d.rm xr),_,
    neighbor_mem d h,Padding.neighbors,Padding.neighbors,degree_bound d dr h l (only_images ha k)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
end
