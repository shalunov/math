import IU1772JumpsCases
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles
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
theorem powers_away_from_limits (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) :
    let N := extension b₀.forcing G
    (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e → Spectrum N n t e) ∧
    (∀ r ∈ N, Infinite N r → ¬ RangeAt D V r →
      ∃ s ∈ M, Next M r s ∧ Next N r s ∧ Regular N s ∧
        (PowerSize N r s ∨ ∃ H ∈ M, H ⊆ D ∧ Limit H ∧ Early L V T E H r ∧ Accum L V T E H r)) := by
  intro N
  refine ⟨fun _ hi _ _ _ l => full_interval d₀ om o hi l B h b₀ sr f g,?_⟩
  intro r rm ir k
  have m := no_new_ordinals (height b₀.forcing B z) rm ir.1.1
  have i : Infinite M r := ⟨ground_initial_of_initial b₀.forcing B g ir.1,ir.2⟩
  obtain ⟨s,sm,rs,_⟩ := h.gch _ m i
  obtain ⟨re,_,nx⟩ := ordinary_next d₀ om o B h b₀ sr f g i k sm rs
  exact ⟨s,sm,rs,nx,re,all_cases d₀ om o B h b₀ sr f g m i sm rs k⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
