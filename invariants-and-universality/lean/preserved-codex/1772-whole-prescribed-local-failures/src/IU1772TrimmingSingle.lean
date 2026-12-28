import IU1772TrimmingUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def stamp (a b w c j : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if a = b ∧ w ∈ c then j else (∅ : ZFSet.{u})

theorem rule_read (u : Allowed N r k Δ T J b v s i a w y q j)
    (l : CutAt N r k Δ T b c) : Rule N J b c v s i a w y q j := by
  obtain ⟨_,_,l',h⟩ := u
  exact cut_one l' l ▸ h

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d

theorem tag (up : copy b x s i ∈ P) (vp : copy a y q j ∈ P)
    (v₁ : Info N x b v) (v₂ : Info N y a w) (e : pair (copy b x s i) (copy a y q j) ∈ E)
    (cut : CutAt N r k Δ T b c) (vb : v ∈ b) :
    CodeBelow N J b y q i ∧ j = stamp a b w b i ∧
      (v ∈ c → y ∈ s ∧ q = stamp a b w c s) := by
  classical
  obtain ⟨xy,h,g⟩ := gate d up vp v₁ v₂ e
  obtain ⟨_,cd,eq,_,small⟩ := (rule_read h cut).resolve_left (fun u => u.1 vb)
  have o := d.sing.1.1.1
  have ar := (mem_sep.mp (metadata d vp).1).1
  have br := (mem_sep.mp (metadata d up).1).1
  have before (ne : a ≠ b) : w ∉ a := by
    rcases o.2.2 _ ar _ br with l|l|l
    · have rev := ((d.cv.simple.2 _ (metadata d up).2.1).2 _ (metadata d vp).2.1).mp xy
      have sb := d.cv.charge _ _ _ _ _ _ v₂ v₁ rev l
      intro m
      have k := o.2.1 _ br _ l _ m
      exact mem_asymm (sb k) (sb k)
    · exact (ne l).elim
    have sb := d.cv.charge _ _ _ _ _ _ v₁ v₂ xy l
    have k := o.2.1 _ ar _ l _ vb
    exact (mem_asymm (sb k) (sb k)).elim
  have high (n : w ∉ a) : j = ∅ ∧ q = ∅ := by
    obtain ⟨_,_,_,p⟩ := g
    obtain ⟨_,i,s⟩ := p.resolve_right (fun h => n h.1)
    exact ⟨zero_unique i,zero_unique s⟩
  refine ⟨cd,?_,?_⟩
  · unfold stamp
    split
    · next t => exact (eq t).symm
    next t =>
      by_cases z : a = b
      · subst a
        exact (high (fun g => t ⟨rfl,g⟩)).1
      exact (high (before z)).1
  intro h
  refine ⟨(small h).1,?_⟩
  unfold stamp
  split
  · next u => exact ((small h).2 u).symm
  next u =>
    by_cases z : a = b
    · subst a
      rcases rule_read g cut with ⟨_,_,m⟩|⟨_,_,_,m,_⟩
      · exact zero_unique m
      exact zero_unique (m fun p => u ⟨rfl,p⟩)
    exact (high (before z)).2

end MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
end
