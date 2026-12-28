import IU1772WiresGround
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => Placement.enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "H₁" => Ample M L (InternalForcing.carrier P₀) (prod e t) (bundle A₁)

variable (om : O ∈ M) (o : Digits O) (am : A ∈ M)
variable (ol : O ⊆ L) (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)
local notation "φ₀" => StationCode.code (Data.space d₀) om o
local notation "Basis" => Anchored (Data.space d₀) φ₀ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e B₀ Ω R
include lbl am ol lang in
theorem original_support (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ) (b : Basis)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (im : I ∈ M) (s : I ⊆ e) (oi : OrdinalSet I) :
    let Q := Prefix.stage d im
    let m := graph_mem d₀.space Q.carrier_mem (P₀).carrier_mem
    let S₁ := slice P₀ Q B m g
    roster d im ∈ M ∧ DenseAt S₁.carrier S₁.orderCode (roster d im) ∧
    ((∀ j (ji : j ∈ I),
      let R := Prefix.stage d (d₀.space.down d.em (s ji))
      let m' := graph_mem d₀.space R.carrier_mem (P₀).carrier_mem
      ChainCondition (slice P₀ R B m' g) t) →
    ∀ p ∈ S₁.carrier, p ∈ roster d im → Supported d im s p) := by
  intro Q m S₁
  have W := d₀.space
  obtain ⟨c,_⟩ := bank_size d₀ hi lbl hn ht hy h
  have dn := (d₀.true_labels hi lbl).1
  obtain ⟨size,closed,_⟩ := every_stage d₀ hi lbl hn ht hy h d im s oi
  have idx := indexed_below W (c.index W) Q.carrier_mem size.2
  obtain ⟨rm,ds⟩ := dense_roster W P₀ Q₀ d im B g h d₀.scale dn hi s oi idx c.lower.idx closed
  refine ⟨rm,ds,?_⟩
  intro cc p pm pr a f eq j ji K jk R x hx y yt k x' hx' y' hy' v sub
  subst p
  obtain ⟨a₀,l⟩ := (is_live W P₀ Q₀ d im B g _).mp pm
  obtain ⟨_,_,_,_,_,_,w⟩ := original_capture d₀ hi lbl B hn ht hy om o am ol lang h z d b
  obtain ⟨N,r,u⟩ := w j (s ji) K jk
  have ct := (u G g).2.2.2.2 (cc _ ji)
  unfold roster ready at pr
  dsimp only at pr
  have settled := (split_iff.mp (mem_sep.mp pr).2).2.2
  exact needed W P₀ Q₀ d im B g ht N s oi ji jk (d₀.ordinal.sub lbl.2.1) r ct
    a₀ l hx yt k hx' hy' v sub settled
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
