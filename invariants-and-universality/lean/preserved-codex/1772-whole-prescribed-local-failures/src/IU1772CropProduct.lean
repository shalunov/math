import IU1772CropStage
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires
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
theorem original_decide (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ)
    (b : Basis) (je : j ∈ e) (ik : pair j K ∈ B₀)
    {G : Set (P₀).Conditions} (g : Generic P₀ G) :
    let Q := Prefix.stage d (d₀.space.down d.em je)
    let m := graph_mem d₀.space Q.carrier_mem (P₀).carrier_mem
    let S₁ := slice P₀ Q B m g
    ∃ N : Code P₀, wire M (prod t t) Q.carrier R j = pull M (prod t t) Q.carrier
      (lifted d₀.space P₀ Q₀ n t (heights P₀ B ht N)) ∧
      ((∀ l (lj : l ∈ j),
      let R := Prefix.stage d (d₀.space.down d.em (d.ord.1 _ je _ lj))
      let m' := graph_mem d₀.space R.carrier_mem (P₀).carrier_mem
      ChainCondition (slice P₀ R B m' g) t) → ChainCondition S₁ t →
        ∀ v ∈ t, ∀ Z ∈ t, TraceAt (extension P₀ G) t (N.get G) v Z →
        ∀ x ∈ Z, ∀ y ∈ Z, ∀ a : S₁.Conditions, Under a.val Z →
          ∃ r, S₁.le r a ∧ Under r.val Z ∧
            Verdict Q.carrier Q.orderCode (guest M t Q.carrier K) x y r.val) := by
  intro Q m S₁
  have W := d₀.space
  obtain ⟨_,_,_,_,_,_,w⟩ := original_capture d₀ hi lbl B hn ht hy om o am ol lang h z d b
  obtain ⟨N,eq,u⟩ := w j je K ik
  refine ⟨N,eq,?_⟩
  intro ih cc v vt Z zt tr x xz y yz a az
  have vert := original_vertical d₀ hi lbl B hn ht hy om o am ol lang h z d b g
    (W.down d.em je) (d.ord.1 _ je) (d.ord.sub je) ih
  obtain ⟨c,l,q⟩ := (u G g).2.2.2.2 cc v vt Z zt tr x xz y yz
  exact decide_under W P₀ Q₀ d (W.down d.em je) B g vert
    (W.down ht zt) ((d₀.ordinal.sub lbl.2.1).sub zt) l q a az
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
