import IU1772RectangleMarksSelect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks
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
theorem actual_marking (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ) (b : Basis)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (im : I ∈ M) (s : I ⊆ e) (oi : OrdinalSet I) :
    let Q := Prefix.stage d im
    let m := graph_mem d₀.space Q.carrier_mem (P₀).carrier_mem
    let S₁ := slice P₀ Q B m g
    let U := ZFSet.sep (Marked S₁.carrier S₁.orderCode (roster d im) t) S₁.carrier
    U ∈ extension P₀ G ∧ DenseAt S₁.carrier S₁.orderCode U ∧
    ((∀ j (ji : j ∈ I),
      let R := Prefix.stage d (d₀.space.down d.em (s ji))
      let m' := graph_mem d₀.space R.carrier_mem (P₀).carrier_mem
      ChainCondition (slice P₀ R B m' g) t) →
    ∀ p ∈ U, Supported d im s p) := by
  intro Q m S₁ U
  have W := d₀.space
  have inc := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  obtain ⟨rm,ds,sup⟩ := original_support d₀ hi lbl B hn ht hy om o am ol lang h z d b g im s oi
  have sc := original_screens d₀ hi lbl B hn ht hy om o am ol lang h z d b g im s oi
  have shape := (original_closure d₀ hi lbl B hn ht hy h d g im s oi).1
  have idx := indexed_part W (base_index W h) d₀.ordinal lbl.1
  refine ⟨marked_mem (generic_space B g) S₁.carrier_mem S₁.order_mem (inc rm) (inc ht),?_,?_⟩
  · intro p pm
    obtain ⟨q,qm,l,r⟩ := ds _ pm
    obtain ⟨u,a,y,f,rfl⟩ := shape _ qm
    obtain ⟨v,vm,w,k⟩ := augment W P₀ hn ht hy d im B g s oi h idx sc qm r
    exact ⟨_,vm,S₁.trans (p := ⟨_,vm⟩) (q := ⟨_,qm⟩) (r := ⟨_,pm⟩) w l,
      mem_sep.mpr ⟨vm,k⟩⟩
  intro ih p pm
  obtain ⟨k,bn,_⟩ := mem_sep.mp pm
  obtain ⟨u,a,y,f,rfl⟩ := shape _ k
  exact inherit_support W P₀ hn ht hy d im B g s (sup ih) k bn
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
