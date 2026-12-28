import IU1772SummitsSeat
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

theorem allows (cut : CutAt N r k Δ T b c)
    (xa : pair x u ∈ R) (ys : pair y z ∈ R) (xg : pair x s ∈ Z) (yg : pair y q ∈ Z)
    (p : Info N u b v) (g : Info N z a w)
    (hx : HeightAt N r O D X Y J R Z x b v i) (hy : HeightAt N r O D X Y J R Z y a w j)
    (e : pair x y ∈ D) : Allowed N r k Δ T J b v s i a w z q j := by
  obtain ⟨db,dc,cb⟩ := sides d.toAtlas cut
  refine ⟨_,dc.cr,cut,?_⟩
  have empty (h : v ∉ c) : EmptySet s := by
    have w := ((list_value dr ha xa p cut xg).resolve_left (fun l => h l.1)).2
    exact fun ⟨_,u,_⟩ => notMem_empty _ (w ▸ u)
  rcases hx with ⟨l,t⟩|⟨vb,B,_,rfl,l⟩
  · exact .inl ⟨l,t,empty fun k => l (cb k)⟩
  have ux := (pair_mem_prod.mp (dr.map.1.1.1 xa)).2
  have zx := (pair_mem_prod.mp (dr.map.1.1.1 ys)).2
  have qy := (pair_mem_prod.mp (ha.fn.1 yg)).2
  refine .inr ⟨vb,l.2.1 _ (rim_contains d dr e) _ zx ys _ qy yg,?_,empty,?_⟩
  · rintro ⟨ab,wa⟩
    subst a
    obtain ⟨_,C,_,rfl,n⟩ := hy.resolve_left fun h => h.1 wa
    have eq := rim_agree d dr e (show Crowns.Active N X R b b x from ⟨_,ux,xa,_,vb,p⟩)
      ⟨_,zx,ys,_,wa,g⟩
    rw [eq] at l
    exact least_unique db.rc.1.1 l n
  intro vc
  obtain ⟨h,m⟩ := list_compatible d dr ha cut xa ys p e xg yg vc
  exact ⟨h,fun ⟨eq,wc⟩ => m ⟨_,zx,ys,_,wc,eq ▸ g⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
end
