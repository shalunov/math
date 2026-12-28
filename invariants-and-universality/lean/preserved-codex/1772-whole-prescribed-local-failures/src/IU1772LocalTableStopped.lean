import IU1772LocalTableNegative
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.LocalTable
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding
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

theorem stopped_graph (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) (ac : Indexing M) (si : i ∈ S) :
    let N := extension b₀.forcing G
    (¬ ∃ U ∈ N, Universal N t U) ∧ Minimum N .unrestricted t e := by
  intro N
  have W := d₀.space
  have sub := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  have no := stopped_negative d₀ om o B hi lbl h b₀ sr f g ac si
  have tm := W.down d₀.bound lbl.2.1
  have em := W.down d₀.bound lbl.2.2.1
  have sq := infinite_square W h om o tm (site_infinite d₀ hi lbl).2.1
  obtain ⟨_,_,_,_,law,_⟩ := full_preservation d₀ om o B am ol lang h b₀ sr f g z
  obtain ⟨_,te,_,pow,_⟩ := law _ hi _ _ _ lbl
  exact (graph_dichotomy (generic_space B g) (extension_indexing B g ac om o)
    (sub tm) (sub em) te (lift_injection sub sq) pow).resolve_left (fun x => no x.1)

theorem next_same (a : Next N n t) (b : Next N n r) : t = r := by
  by_contra h
  rcases comparable a.2.1.1 b.2.1.1 with k|k
  · exact b.2.2 _ (ord_cut a.2.1.1 b.2.1.1 k h) ⟨a.1,a.2.1⟩
  exact a.2.2 _ (ord_cut b.2.1.1 a.2.1.1 k (Ne.symm h)) ⟨b.1,b.2.1⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.LocalTable
end
