import IU1772EastonCut
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads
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
variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
variable (B : GroundZF M)
include B hi lbl in
theorem easton (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (im : i ∈ M) (sub : i ⊆ D) (sm : insert i i ∈ M) (inc : insert i i ⊆ D) :
    (let N := extension b₀.forcing G
    let Q := b₀.left im sub
    let Gq := b₀.project im sub '' G
    let Z := extension Q Gq
    Generic Q Gq ∧ Regular N n ∧ SequenceAgreement M Z N n ∧ SubsetAgreement M Z N n ∧
      ∀ I ∈ n, ∀ Y ∈ M, ∀ a ∈ N, IsFunc I Y a → ∃ w : Code Q, w.get Gq = a) ∧
    insert i i ∈ D ∧
    ∀ a b c, Labels L V T E (insert i i) a b c →
      let N := extension b₀.forcing G
      let Q := b₀.left sm inc
      let Gq := b₀.project sm inc '' G
      let Z := extension Q Gq
      e ∈ a ∧ Generic Q Gq ∧ Regular N a ∧ SequenceAgreement M Z N a ∧ SubsetAgreement M Z N a ∧
        ∀ I ∈ a, ∀ Y ∈ M, ∀ u ∈ N, IsFunc I Y u → ∃ w : Code Q, w.get Gq = u := by
  have j := next_index d₀ hi lbl
  refine ⟨at_cut d₀ om o hi lbl B h b₀ sr f g im sub,j,?_⟩
  intro a b c l
  exact ⟨(spaced d₀ j l hi lbl (mem_insert _ _)).2.2,
    at_cut d₀ om o j l B h b₀ sr f g sm inc⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
