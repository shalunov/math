import IU1772AddressAssign
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Address
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}

structure Named (N r O k D A F U G I X R : ZFSet.{u}) : Prop extends
    Filtration.Placed N r O k D A F U G where
  rmaps : R ∈ N
  inj : Injects r X R
  seen : ∀ x y, pair x y ∈ R → Assignment N r k D A F G I x y

theorem address_unique (pc : Filtration.Placed N r O k D A F U G)
    (p : Assignment N r k D A F G I x z) (q : Assignment N r k D A F G I y z) :
    x = y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_,_,⟨f,_,e,l⟩,_⟩ := p
  obtain ⟨_,_,⟨g,_,w,h⟩,_⟩ := assigned q
  have eq := (pair_inj.mp (pc.unique _ _ _ w e)).2
  subst g
  obtain ⟨_,⟨_,_,_,inj,_⟩,_⟩ := pc.reads _ _ _ e
  exact inj.2 _ _ _ l h

theorem assigned_guest (d : Atlas N r O t k Δ T U I) (py : Pow N (prod r r) Y)
    (dm : D ∈ N) (low : LowGraph N r r D) :
    ∃ A F G R, Named N r O k D A F U G I (raws N r k Δ T (degrees N r O) Y) R := by
  obtain ⟨A,F,G,pc⟩ := Filtration.place d dm low
  have m := raws_mem d py.1
  obtain ⟨R,m,f,g⟩ := internal_choice d.space d.ac d.rm m (assign_mem d pc m)
    (fun _ h => assign_exists d pc py h)
  exact ⟨_,_,_,_,pc,m,⟨f,fun _ _ _ a b => address_unique pc (g _ _ a) (g _ _ b)⟩,g⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Address
end
