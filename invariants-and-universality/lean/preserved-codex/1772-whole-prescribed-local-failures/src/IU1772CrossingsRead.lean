import IU1772CrossingsDirections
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

variable (d : Atlas N r O t k Δ T U I)
include d
variable (pc : Address.Named N r O k D A F U G I X R)
include pc

theorem facing_read (u : pair x (name b v i j h s) ∈ R) (g : pair y (name c w o f l z) ∈ R) :
    Facing N r k U I b v i j c o l z ↔ pair x y ∈ D ∧ (b = c ∨ b ∈ c) := by
  obtain ⟨xb,⟨a,_,num⟩,⟨p,_,rp,xi⟩,ptr,_,_,bg,_⟩ := assigned (pc.seen _ _ u)
  obtain ⟨yc,_,⟨q,_,rq,yo⟩,_,e,er,cg,rfl⟩ := assigned (pc.seen _ _ g)
  have same (eq : b = c) : Along N U b i o ↔ pair x y ∈ D := by
    subst c
    have k := (pair_inj.mp (pc.unique _ _ _ rq rp)).2
    subst q
    exact along_read d pc rp xi yo
  have old (lt : b ∈ e) : pair b i ∈ record N r D F G e c y ↔ pair x y ∈ D :=
    (read_old d pc.toPlaced cg lt xb rp xi).trans
      ((pc.simp.2 _ (pair_mem_prod.mp (pc.fn.1 yc)).1).2 _ (pair_mem_prod.mp (pc.fn.1 xb)).1)
  constructor
  · rintro (⟨r,t⟩|⟨lt,_,m,_,j,h⟩)
    · exact ⟨(same r).mp t,.inl r⟩
    have eq := band_unique j cg
    subst m
    refine ⟨?_,.inr lt⟩
    rcases h with ⟨k,t⟩|⟨rfl,via⟩
    · exact (old k).mp t
    exact (via_read d pc cg rq ptr yo).mp via
  rintro ⟨t,eq|lt⟩
  · exact .inl ⟨eq,(same eq).mpr t⟩
  refine .inr ⟨lt,fun _ z => earlier d pc.toFlow xb yc lt t num z,e,er,cg,?_⟩
  have ib := next_inf bg.2.1 bg.2.2.2
  by_cases eq : b = e
  · subst e
    exact .inr ⟨rfl,(via_read d pc cg rq ptr yo).mpr t⟩
  have be := ord_cut ib.1.1 cg.2.1.1.1 (contained cg ib lt) eq
  exact .inl ⟨be,(old be).mpr t⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crossings
end
