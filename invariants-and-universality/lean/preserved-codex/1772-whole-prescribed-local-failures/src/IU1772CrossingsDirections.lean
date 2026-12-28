import IU1772CrossingsTest
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crossings
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

theorem name_mem (W : Space N) (a : name b v i j h s ∈ N) :
    b ∈ N ∧ v ∈ N ∧ i ∈ N ∧ j ∈ N ∧ h ∈ N ∧ s ∈ N := by
  have t : Transitive N := fun _ h _ l => W.down h l
  obtain ⟨bm,k⟩ := field_mem t a
  obtain ⟨p,q⟩ := field_mem t k
  obtain ⟨u,w⟩ := field_mem t p
  obtain ⟨z,g⟩ := field_mem t q
  exact ⟨bm,u,w,(field_mem t z).1,(field_mem t z).2,g⟩

theorem faces_read (W : Space N) (a : name b v i j h s ∈ N) (g : name c w o f l z ∈ N) :
    Faces N r k U I (name b v i j h s) (name c w o f l z) ↔ Facing N r k U I b v i j c o l z := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,_,_,q,j⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := name_eq.mp u
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := name_eq.mp q
    exact j
  intro e
  obtain ⟨b,v,i,j,h,s⟩ := name_mem W a
  obtain ⟨c,w,o,f,l,z⟩ := name_mem W g
  exact ⟨_,b,_,v,_,i,_,j,_,h,_,s,rfl,_,c,_,w,_,o,_,f,_,l,_,z,rfl,e⟩

variable (d : Atlas N r O t k Δ T U I)
include d
variable (pc : Address.Named N r O k D A F U G I X R)
include pc

theorem along_read (a : pair b (pair h f) ∈ G) (p : pair x i ∈ f) (q : pair y o ∈ f) :
    Along N U b i o ↔ pair x y ∈ D := by
  obtain ⟨_,⟨H,m,u,inj,g⟩,_⟩ := pc.reads _ _ _ a
  obtain ⟨xt,ib⟩ := pair_mem_prod.mp (inj.1.1 p)
  obtain ⟨yt,ob⟩ := pair_mem_prod.mp (inj.1.1 q)
  rw [g _ xt _ yt _ ib _ ob p q]
  exact ⟨fun ⟨_,_,v,e⟩ => d.localGraphs.unique _ _ _ v u ▸ e,fun e => ⟨_,m,u,e⟩⟩

theorem via_read (w : Band N r k b c) (a : pair c (pair l f) ∈ G)
    (p : SlotOf N r G I b x j) (q : pair y o ∈ f) :
    Via N U I c j o l ↔ pair x y ∈ D := by
  obtain ⟨g,m,t,i,ic,u,v⟩ := slot_read pc.toPlaced w a p
  rw [← along_read d pc a u q]
  constructor
  · rintro ⟨g',_,s,i',_,l,e⟩
    have eq := d.charts.unique _ _ _ s t
    subst g'
    exact (d.charts.reads _ _ _ _ w t).2 _ _ _ l v ▸ e
  exact fun e => ⟨_,m,t,i,ic,v,e⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crossings
end
