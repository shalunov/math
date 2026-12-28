import IU1772GapsKeep
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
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
theorem full_preservation_iff (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    let N := extension b₀.forcing G
    (∀ i, i ∈ D → ∀ n t e, Labels L V T E i n t e →
      Regular N n ∧ Regular N e ∧
      ∀ im : insert i i ∈ M, ∀ sub : insert i i ⊆ D,
        ChainCondition (b₀.left im sub) e) ∧
    (∀ r ∈ M, Regular M r → ∀ I, Drop N r I →
      ∃ i ∈ D, ∃ n t e, Labels L V T E i n t e ∧ I = n ∧ r = t ∧
      ∃ im : insert i i ∈ M, ∃ sub : insert i i ⊆ D,
        let Q := b₀.left im sub
        let Gq := b₀.project im sub '' G
        Generic Q Gq ∧ ∃ w : Code Q, Cofinal n t (w.get Gq)) ∧
    (Preserves M N ↔ ¬ Forbidden B b₀.forcing G) ∧
    (Preserves M N ↔ (∀ i, i ∈ D → ∀ n t e, Labels L V T E i n t e →
      ∀ im : insert i i ∈ M, ∀ sub : insert i i ⊆ D,
        let Q := b₀.left im sub
        let Gq := b₀.project im sub '' G
        ∀ w : Code Q, ¬ Cofinal n t (w.get Gq))) := by
  intro N
  refine ⟨?_,fun _ rm rr _ d => drop_exact d₀ om o B h b₀ sr f g rm rr d,
    preservation_iff B g,preservation_test d₀ om o B h b₀ sr f g⟩
  intro i hi n t e l
  exact ⟨(at_cut d₀ om o hi l B h b₀ sr f g (d₀.space.down d₀.dom hi)
    (h.cf.1.1 _ hi)).2.1,eta_regular d₀ om o hi l B h b₀ sr f g,
    fun im sub => inclusive_cc hi d₀ om o l h b₀ sr f im sub⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
