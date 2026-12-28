import IU1772StackArithmetic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
variable (B : GroundZF M)
include B in
theorem continuum_and_singulars (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) :
    let N := extension b₀.forcing G
    (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e → Spectrum N n t e) ∧
    (∀ r ∈ N, Infinite N r → ¬ RangeAt D V r →
      ∃ s ∈ M, Next M r s ∧ Regular N s ∧ Next N r s ∧ PowerSize N r s) ∧
    SingularLaw N ∧
    (ArithmeticPart N D V ↔ Preserves M N) ∧
    (ArithmeticPart N D V ↔ ¬ Forbidden B b₀.forcing G) ∧
    (D ⊆ S → ArithmeticPart N D V ∧ Preserves M N ∧ ¬ Forbidden B b₀.forcing G) ∧
    (∀ J', Display N D V J' → Preserves M N ∧ ¬ Forbidden B b₀.forcing G) := by
  intro N
  have a := arithmetic_iff d₀ om o B h b₀ sr f g z
  have b := preservation_iff B g
  have q := (preservation_by_projections d₀ om o B h b₀ sr f g).2.2.1
  refine ⟨fun _ k _ _ _ l => full_interval d₀ om o k l B h b₀ sr f g,
    fun _ rm ir k => away d₀ om o B h b₀ sr f g z rm ir k,
    all_singular d₀ om o B h b₀ sr f g z,a,a.trans b,fun u => ⟨a.mpr (q u).1,q u⟩,?_⟩
  intro J' v
  have m := a.mp (display_arithmetic v)
  exact ⟨m,b.mp m⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
