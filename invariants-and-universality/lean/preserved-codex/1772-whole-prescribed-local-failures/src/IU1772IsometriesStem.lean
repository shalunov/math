import IU1772PlantingProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Isometries
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def Stem (N r k I E x u : ZFSet.{u}) :=
  ∀ T : ZFSet.{u} → Prop, (∀ v, pair x v ∈ E → T v) →
    (∀ v w, T v → Arrow N r k I v w → (∀ y, pair y w ∉ E) → T w) → T u

theorem stem_here (a : pair x u ∈ E) : Stem N r k I E x u := fun _ h _ => h u a

theorem stem_step (a : Stem N r k I E x u) (e : Arrow N r k I u v)
    (h : ∀ y, pair y v ∉ E) : Stem N r k I E x v := fun _ l s => s _ _ (a _ l s) e h

theorem stem_cases (a : Stem N r k I E x u) :
    pair x u ∈ E ∨ ((∀ y, pair y u ∉ E) ∧ ∃ v, Stem N r k I E x v ∧ Arrow N r k I v u) := by
  have k := a (fun u => Stem N r k I E x u ∧ (pair x u ∈ E ∨
    ((∀ y, pair y u ∉ E) ∧ ∃ v, Stem N r k I E x v ∧ Arrow N r k I v u)))
    (fun _ l => ⟨stem_here l,.inl l⟩) (fun _ _ l e g =>
      ⟨stem_step l.1 e g,.inr ⟨g,_,l.1,e⟩⟩)
  exact k.2

variable (pl : Planted N r O t k Y Z I D F P U A H K E)
include pl

theorem stem_image (a : Stem N r k I E x u) (b : pair y u ∈ E) : x = y :=
  (injection pl).2 _ _ _ ((stem_cases a).resolve_right fun h => h.1 _ b) b

theorem advance (a : Stem N r k I E x u) (xr : x ∈ r)
    (e : pair u v ∈ forest N r O t k Y Z I) :
    ∃ y ∈ r, Stem N r k I E y v ∧ (x = y ∨ pair x y ∈ D) := by
  rcases (rel_pair.mp e).2.2 with p|p
  · by_cases l : ∃ y, pair y v ∈ E
    · obtain ⟨y,b⟩ := l
      have yr := (pair_mem_prod.mp (pl.sub b)).1
      obtain ⟨z,c,j⟩ := Planting.up pl b p
      have eq := stem_image pl a c
      subst z
      exact ⟨_,yr,stem_here b,.inr (((pl.marks.simple.2 _ yr).2 _ xr).mp j)⟩
    exact ⟨_,xr,stem_step a p (fun y h => l ⟨y,h⟩),.inl rfl⟩
  rcases stem_cases a with g|⟨_,w,h,b⟩
  · obtain ⟨y,c,j⟩ := Planting.up pl g p
    exact ⟨_,(pair_mem_prod.mp (pl.sub c)).1,stem_here c,.inr j⟩
  exact ⟨_,xr,only_parent pl.host b p ▸ h,.inl rfl⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Isometries
end
