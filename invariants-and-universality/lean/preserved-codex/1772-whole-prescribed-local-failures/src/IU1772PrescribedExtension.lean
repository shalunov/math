import IU1772PrescribedGeneric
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

theorem extension_base (B : GroundZF M) {Q : InternalForcing M}
    {G : Set Q.Conditions} (g : Generic Q G) :
    GroundBase (extension Q G) := by
  have W := generic_space B g
  refine ⟨fun _ _ m n => W.double m n,?_,fun _ _ m n => W.prod m n⟩
  intro x xm
  obtain ⟨a,rfl⟩ := code_exists xm
  obtain ⟨b,h⟩ := cover_name B a
  obtain ⟨ab,tr⟩ := h g
  let v := two xm xm
  obtain ⟨c,cm,read⟩ := select W (b.mem G) v
    (Test.someIn W (parameter v 0) (Test.mem input.up Slot.new))
  suffices c = sUnion (a.get G) by rwa [← this]
  ext y
  rw [read, mem_sUnion]
  constructor
  · exact fun k => k.2
  rintro ⟨w,k,l⟩
  exact ⟨tr w (tr _ ab w k) _ l,w,k,l⟩

theorem unchanged_ordinals (B : GroundZF M) (z : CollectionZF M)
    {Q : InternalForcing M} {G : Set Q.Conditions} (g : Generic Q G) :
    ∀ x, OrdinalSet x → (x ∈ extension Q G ↔ x ∈ M) :=
  fun _ o => ⟨fun xm => no_new_ordinals (Continuum.height Q B z) xm o,
    fun xm => ground_subset_extension Q (B.basic.checkFragment Q) g xm⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prescribed
end
