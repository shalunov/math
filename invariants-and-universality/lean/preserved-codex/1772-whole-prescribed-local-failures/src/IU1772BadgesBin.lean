import IU1772BadgesSlots
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}

def raws (N r k Δ T C Y : ZFSet.{u}) := pairSep (ValidAt N r k Δ T C) r (bin C r Y)

theorem raw_view (e : x ∈ raws N r k Δ T C Y) :
    ∃ b v i j h s, x = name b v i j h s ∧
    ∃ a c, Band N r k a b ∧ ChoiceAt Δ T a b c ∧
      v ∈ C ∧ i ∈ b ∧ j ∈ b ∧ h ∈ b ∧ s ∈ Short N c (prod b b) := by
  obtain ⟨b,_,y,_,rfl,a,_,c,_,w,l,g⟩ := mem_pairSep.mp e
  obtain ⟨v,p,i,q,j,m,h,u,s,n,rfl⟩ := bin_view g
  exact ⟨_,_,_,_,_,_,rfl,_,_,w,l,p,q,m,u,n⟩

theorem raw_data (e : name b v i j h s ∈ raws N r k Δ T C Y) :
    ∃ a c, Band N r k a b ∧ ChoiceAt Δ T a b c ∧
      v ∈ C ∧ i ∈ b ∧ j ∈ b ∧ h ∈ b ∧ s ∈ Short N c (prod b b) := by
  obtain ⟨_,_,a,_,c,_,w,l,g⟩ := rel_pair.mp e
  obtain ⟨⟨v,i⟩,⟨j,h⟩,s⟩ := bin_iff.mp g
  exact ⟨_,_,w,l,v,i,j,h,s⟩

variable (d : Atlas N r O t k Δ T U I)
include d

theorem raws_mem (ym : Y ∈ N) : raws N r k Δ T (degrees N r O) Y ∈ N := by
  have W := d.space
  have cm := degrees_mem d
  have v := (((two d.tau cm).cons d.index).cons (km d.toCut)).cons d.rm
  exact relation W d.rm (bin_mem W cm d.rm ym) v _
    (validTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up (parameter v 4).up.up Slot.new.up Slot.new)

theorem raw_iff (py : Pow N (prod r r) Y) (w : Band N r k a b) (l : ChoiceAt Δ T a b c) :
    pair b y ∈ raws N r k Δ T (degrees N r O) Y ↔
      y ∈ bin (degrees N r O) b (Short N c (prod b b)) := by
  have o := d.sing.1.1.1
  constructor
  · intro e
    obtain ⟨_,_,p,_,q,_,z,f,g⟩ := rel_pair.mp e
    have eq := band_unique z w
    subst p
    exact cut_unique f l ▸ g
  intro e
  have g := (level_band d w l).2
  refine rel_pair.mpr ⟨w.1,?_,a,o.1 _ w.1 _ w.2.2.2.1,c,g.cr,w,l,e⟩
  obtain ⟨v,p,i,q,j,m,h,u,s,n,rfl⟩ := bin_view e
  have sub := o.1 _ w.1
  exact bin_iff.mpr ⟨⟨p,sub _ q⟩,⟨sub _ m,sub _ u⟩,
    (py.2 _).mpr ⟨(short_iff.mp n).2.1,fun _ k => sub_product sub sub ((short_iff.mp n).1 k)⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
end
