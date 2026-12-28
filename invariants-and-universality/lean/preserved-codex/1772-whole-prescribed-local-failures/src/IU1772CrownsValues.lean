import IU1772CrownsLists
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
variable (ha : Lists N r O k Δ T D X R Y Z)
include ha

omit d in
theorem list_value (l : pair x y ∈ R) (p : Info N y b v) (cut : CutAt N r k Δ T b c)
    (g : pair x s ∈ Z) :
    (v ∈ c ∧ s = halo N r O D X R b c x) ∨ (v ∉ c ∧ s = ∅) := by
  obtain ⟨y',_,j,b',_,v',_,h,c',_,e,q⟩ := ha.read _ _ g
  have eq := single_value dr.map.1.1 j l
  subst y'
  obtain ⟨rfl,rfl⟩ := info_unique h p
  have eq := cut_one e cut
  subst c'
  rcases q with ⟨a,_,_,rfl,rfl⟩|⟨n,z⟩
  · exact .inl ⟨a,rfl⟩
  exact .inr ⟨n,zero_unique z⟩

omit d dr in
theorem only_images (g : pair x s ∈ Z) : ∀ y ∈ s, ∃ z, pair z y ∈ R := by
  intro y l
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,rfl⟩|⟨_,k⟩⟩ := ha.read _ _ g
  · obtain ⟨_,z,_,e⟩ := collect_iff.mp l
    exact ⟨_,e⟩
  exact (k ⟨_,l,rfl⟩).elim

theorem list_stock (l : pair x y ∈ R) (p : Info N y b v) (cut : CutAt N r k Δ T b c)
    (g : pair x s ∈ Z) : s ∈ Keys.stock N X b c := by
  rcases list_value dr ha l p cut g with ⟨h,rfl⟩|⟨_,rfl⟩
  · exact halo_stock d dr cut ⟨_,(pair_mem_prod.mp (dr.map.1.1.1 l)).2,l,_,h,p⟩
  have m := (sides d.toAtlas cut).2.1
  exact void_stock d.space (cmem m) m.rc.1.1 m.tc

theorem rim_keys (cut : CutAt N r k Δ T b c) (a : Active N X R b b x)
    (h : y ∈ rim N r O D X R b b x) (p : pair y z ∈ R) (g : pair y s ∈ Z) :
    pair z s ∈ Keys.keys N X b c := by
  have zx := (pair_mem_prod.mp (dr.map.1.1.1 p)).2
  obtain ⟨j,i,w,_,q⟩ := d.cv.total _ zx
  obtain ⟨jb,u⟩ := rim_stage d dr a (fun _ l => l) h p q
  refine key_iff.mpr ⟨(info_stack q zx).mpr jb,?_⟩
  by_cases e : j = b
  · subst j
    exact list_stock d dr ha p q cut g
  obtain ⟨n,_,v⟩ := cuts d.toAtlas i
  have sub := (sides d.toAtlas v).2.2
  have eq := ((list_value dr ha p q v g).resolve_left fun l => u e (sub l.1)).2
  subst s
  have m := (sides d.toAtlas cut).2.1
  exact void_stock d.space (cmem m) m.rc.1.1 m.tc

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
end
