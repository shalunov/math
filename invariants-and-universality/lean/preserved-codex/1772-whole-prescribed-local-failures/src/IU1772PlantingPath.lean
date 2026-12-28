import IU1772SproutsProduct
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


def span (N O X S R : ZFSet.{u}) :=
  ZFSet.sep (fun y => ∃ x ∈ S, Meets N O X R x y) X

theorem span_mem (W : Space N) (om : O ∈ N) (xm : X ∈ N) (sm : S ∈ N) (rm : R ∈ N) :
    span N O X S R ∈ N := by
  have v := ((two sm rm).cons xm).cons om
  exact sep_mem W xm v _ (Test.someIn W (parameter v 2) (meetsTest W (parameter v 0).up (parameter v 1).up (parameter v 3).up Slot.new input.up))

theorem span_read (W : Space N) (o : Digits O) (xm : X ∈ N) :
    y ∈ span N O X S R ↔ y ∈ X ∧ (y ∈ S ∨ ∃ x ∈ span N O X S R, pair x y ∈ R) := by
  have eq : ∀ a, a ∈ span N O X S R ↔
      a ∈ X ∧ ∃ b ∈ S, Joined (el X) (fun i j => pair i j ∈ R) b a := by
    intro a
    simp only [span,mem_sep,meets_iff W o xm]
  rw [eq]
  refine and_congr_right fun hy => ?_
  constructor
  · rintro ⟨a,sa,j⟩
    have l := j.2.2 (fun b => b ∈ span N O X S R ∧ (b ∈ S ∨ ∃ x ∈ span N O X S R, pair x b ∈ R))
      ⟨(eq _).mpr ⟨j.1,_,sa,Routes.self j.1⟩,.inl sa⟩
    refine (l ?_).2
    intro b hb c hc m e
    obtain ⟨_,u,us,v⟩ := (eq _).mp m.1
    exact ⟨(eq _).mpr ⟨hc,u,us,chain v (Routes.edge hb hc e)⟩,.inr ⟨_,m.1,e⟩⟩
  rintro (h|⟨x,h,e⟩)
  · exact ⟨_,h,Routes.self hy⟩
  obtain ⟨hx,u,us,v⟩ := (eq _).mp h
  exact ⟨u,us,chain v (Routes.edge hx hy e)⟩


end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
