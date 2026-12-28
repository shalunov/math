import IU1772PlantingParent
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

theorem exact_child (a : pair x u ∈ E) (l : Light N r D t x)
    (vp : v ∈ Events.pool O r t Y Z) (e : Arrow N r k I u v) :
    ∃ y, pair y v ∈ E := by
  obtain ⟨xr,up⟩ := pair_mem_prod.mp (pl.sub a)
  obtain ⟨n,_,p,_,b,_,c,_,rfl⟩ := pool_view up
  obtain ⟨j,_,q,_,m,_,s,_,rfl⟩ := pool_view vp
  obtain ⟨v,w,h⟩ := arrow_read e
  obtain ⟨y,yr,pr,ne,z,g⟩ := low_complete pl.host.toStock pl.marks xr l (parts pl a).2.2.1 h pl.hf
  obtain ⟨o,k,_⟩ := (fn pl).2 _ yr
  obtain ⟨i,_,d,_,t',_,s',_,rfl⟩ := pool_view (pair_mem_prod.mp (pl.sub k)).2
  obtain ⟨v',w',_⟩ := arrow_read (down pl a k pr ne)
  obtain ⟨_,t₀,s₀,_⟩ := parts pl k
  have eq : i = j := (step_one v').trans (step_one v).symm
  have ed := single_value pl.host.inj.1 w' w
  have et := single_value pl.marks.kf t₀ g
  have es := single_value pl.hf s₀ z
  subst i d t' s'
  exact ⟨_,k⟩

theorem edge_iff (a : pair x u ∈ E) (b : pair y v ∈ E) :
    pair x y ∈ D ↔ pair u v ∈ forest N r O t k Y Z I := by
  obtain ⟨xr,up⟩ := pair_mem_prod.mp (pl.sub a)
  obtain ⟨yr,vp⟩ := pair_mem_prod.mp (pl.sub b)
  constructor
  · intro e
    have ne : x ≠ y := fun eq => (pl.marks.simple.2 _ xr).1 (eq.symm ▸ e)
    exact rel_pair.mpr ⟨up,vp,(oriented pl.marks.toParents e).symm.imp
      (fun g => down pl a b g ne) (fun g => down pl b a g ne.symm)⟩
  intro e
  rcases (rel_pair.mp e).2.2 with t|t
  · obtain ⟨z,l,h⟩ := Planting.up pl b t
    have eq := (injection pl).2 _ _ _ l a
    subst z
    exact ((pl.marks.simple.2 _ yr).2 _ xr).mp h
  obtain ⟨z,l,h⟩ := Planting.up pl a t
  have eq := (injection pl).2 _ _ _ l b
  subst z
  exact h

end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
