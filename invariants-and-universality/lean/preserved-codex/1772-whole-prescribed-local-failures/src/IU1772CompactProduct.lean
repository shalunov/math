import IU1772CompactClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop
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
theorem original_list (h : Hyp M D L) (z : CollectionZF M)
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
        ∀ x ∈ Z, ∀ f ∈ Short M n (entries e t), ∀ a : S₁.Conditions, Under a.val Z →
          ∃ r, S₁.le r a ∧ Under r.val Z ∧
            ∀ y ∈ Z, ∀ w ∈ t, pair j (image y w) ∈ f →
            Verdict Q.carrier Q.orderCode (guest M t Q.carrier K) x y r.val) := by
  intro Q m S₁
  have W := d₀.space
  have U := generic_space B g
  have inc := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  have jm := W.down d.em je
  obtain ⟨N,eq,k⟩ := original_decide d₀ hi lbl B hn ht hy om o am ol lang h z d b je ik g
  refine ⟨N,eq,?_⟩
  intro ih cc v vt Z zt tr x xz f fs a az
  obtain ⟨shape,cl⟩ := original_closure d₀ hi lbl B hn ht hy h d g jm
    (d.ord.1 _ je) (d.ord.sub je)
  have idx := (at_prefix d₀ hi lbl B hn ht hy h d je ik g).1
  have zm := W.down ht zt
  have km := (books_iff.mp (pair_mem_prod.mp (d.schedule.1.1 ik)).2).2.1
  obtain ⟨_,fm,l,m,o',q⟩ := short_iff.mp fs
  exact simultaneous U S₁ (inc zm) (P := Q) shape cl idx
    (fun _ k => ((is_live W P₀ Q₀ d jm B g _).mp k).1)
    (fun _ a _ b => (slice_le W P₀ Q₀ d jm B g a b).mp)
    (inc Q.carrier_mem) (inc Q.order_mem) (inc (guest_mem W ht Q.carrier_mem km))
    (inc ht) (inc jm) (inc (W.down zm xz)) (inc fm)
    ⟨l,m,o',lift_injection inc q⟩ (inc hn) d.reg.1.1 (k ih cc v vt Z zt tr x xz) a az
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
