import IU1772PrescribedExtension
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prescribed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming Fusion.Crowns Fusion.Summits
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

theorem dense_of_truth (B : GroundZF M) [Countable ↥M] (Q : InternalForcing M)
    (w : Nat → ZFSet.{u}) (hw : Names Q w) (φ : Sentence)
    (h : ∀ G : Set Q.Conditions, Generic Q G → ∃ p ∈ G, Force Q p w φ) :
    ∀ p : Q.Conditions, ∃ q : Q.Conditions, Q.le q p ∧ Force Q q w φ := by
  intro p
  obtain ⟨G,g,hp⟩ := generic_through Q p
  obtain ⟨q,hq,e⟩ := h G g
  obtain ⟨r,_,u,v⟩ := g.directed hp hq
  exact ⟨r,u,force_mono B φ hw v e⟩

theorem density (B : GroundZF M) [Countable ↥M] (Q : InternalForcing M)
    (dm : D ∈ M) (vm : V ∈ M) (jm : J ∈ M)
    (h : ∀ G : Set Q.Conditions, Generic Q G → ¬ Forbidden B Q G ∧
      Display (extension Q G) D V J) :
    ¬ Forbidden B Q Set.univ ∧
    (∀ p : Q.Conditions, ∃ q : Q.Conditions, Q.le q p ∧ Force Q q
      (triple (Code.old B Q dm) (Code.old B Q vm) (Code.old B Q jm))
      (displayCode (ground_space Q B))) := by
  constructor
  · rintro (⟨r,rm,k,d,dr,p,_,u⟩|⟨r,rm,o,d,d₀,cf,t,td,p,_,u⟩)
    · obtain ⟨G,g,hp⟩ := generic_through Q p
      exact (h G g).1 (.inl ⟨r,rm,k,d,dr,p,hp,u⟩)
    obtain ⟨G,g,hp⟩ := generic_through Q p
    exact (h G g).1 (.inr ⟨r,rm,o,d,d₀,cf,t,td,p,hp,u⟩)
  apply dense_of_truth B Q _ ((Code.args_names (Code.old B Q vm) (Code.old B Q jm)).more
    (Code.old B Q dm).inside (Code.old B Q dm).hereditary)
  intro G g
  have k := forced_display B g (Code.old B Q dm) (Code.old B Q vm) (Code.old B Q jm)
  rw [Code.old_get B dm g,Code.old_get B vm g,Code.old_get B jm g] at k
  exact k.mp (h G g).2

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prescribed
end
