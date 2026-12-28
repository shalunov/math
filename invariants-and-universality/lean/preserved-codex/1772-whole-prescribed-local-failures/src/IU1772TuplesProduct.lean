import IU1772TuplesCoordinate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories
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
variable (am : A ∈ M) (ol : O ⊆ L)
    (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)

variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
include B am ol lang hi lbl in

theorem continued_graph (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) (out : i ∉ S) :
    let N := extension b₀.forcing G
    ∃ U ∈ N, Universal N t U ∧ Minimum N .unrestricted t {∅} := by
  have W := d₀.space
  have hn := W.down d₀.bound lbl.1
  have ht := W.down d₀.bound lbl.2.1
  obtain ⟨_,hy⟩ := W.power (W.prod ht ht)
  obtain ⟨_,_,_,_,d,b,pr,gq,_⟩ :=
    (Rectangles.branches d₀ om o hi lbl B hn ht hy h b₀ sr f g).2 out
  obtain ⟨c,_,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨_,_,ns,_⟩ := isolated_law d₀ hi lbl B hn ht hy h z d _ gq
  obtain ⟨_,U,_,law⟩ := isolated_universal d₀ hi lbl B hn ht hy om o am ol lang h z d b
  exact lift_site d₀ om o B hi lbl h b₀ sr f g c _ pr ns (U.mem _) (law _ gq).2.1
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
end
