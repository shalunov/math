import IU1772RealizationBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank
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

include lbl B am ol lang in
theorem every_name (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ) (b : Basis) :
    let Q := Prefix.stage d d.em
    ∃ H U : Code Q, ReadsTable Q (pull M (prod t t) Q.carrier H₀) H ∧
      (∀ G : Set Q.Conditions, Generic Q G → U.get G = openGraph t (H.get G) ∧
        Simple t (U.get G)) ∧
      ∀ A : Code Q, ∃ K ∈ books M Q.carrier t, ∃ j, ∃ je : j ∈ e, pair j K ∈ B₀ ∧
        K ⊆ prod (prod t t) (Prefix.stage d (d₀.space.down d.em je)).carrier ∧
        ∃ Z : Code Q, ∀ G : Set Q.Conditions, Generic Q G → Simple t (A.get G) →
          Decodes Q t K G (A.get G) ∧
            Relative.Induced (extension Q G) t (A.get G) t (U.get G) (Z.get G) := by
  intro Q
  have W := d₀.space
  obtain ⟨_,_,_,_,_,_,all⟩ := actual_stations d₀ hi lbl B hn ht hy om o am ol lang h z d b
  obtain ⟨c,_,_,_,u,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  obtain ⟨_,_,ps⟩ := positions W h c.lower.idx rn dn hi c.upper.idx nt
  obtain ⟨H,r⟩ := host_name d B
  obtain ⟨U,w⟩ := open_name B ht H
  obtain ⟨f,_,cc,_⟩ := every_stage d₀ hi lbl hn ht hy h d d.em (fun _ a => a) d.ord
  have ix := indexed_below W (c.index W) f.1 f.2
  refine ⟨H,U,r,fun G g => ⟨w G g,?_⟩,?_⟩
  · rw [w G g]
    exact host_simple W P₀ hn ht hy d r g
  intro X₀
  obtain ⟨K,k,q⟩ := nice_name B h ix d.em te cc X₀
  obtain ⟨j,je,ik,s⟩ := locate d h c u k
  obtain ⟨N,eq,chain⟩ := all _ je _ ik
  have jm := W.down d.em je
  obtain ⟨y,l,_⟩ := every_stage d₀ hi lbl hn ht hy h d jm (fun _ => d.ord.1 _ je _) (d.ord.sub je)
  have idc := indexed_below W (c.index W) y.1 y.2
  obtain ⟨Ng,Z,_,emb⟩ := embedded W P₀ hn ht hy d je ik B d₀.dom dn hi nt.2.1.1 ps idc l N eq
    (fun G g => (chain G g).2.2.2.2.2.2.2.1) r w
  refine ⟨K,k,j,je,ik,s,Z,?_⟩
  intro G g v
  obtain ⟨_,_,simple,p,m⟩ := emb G g
  have a : Decodes Q t K G (openGraph t (Ng.get G)) := by
    refine ⟨simple,?_⟩
    intro x hx y hy l
    have ne : x ≠ y := fun e => by subst x;exact mem_irrefl _ l
    rw [openGraph,rel_pair,and_iff_right hx,and_iff_right hy,and_iff_right ne,p x hx y hy l]
    exact read_trace _ _ s
  have v' : Decodes Q t K G (X₀.get G) :=
    ⟨v,fun _ a _ b _ => q _ g _ (pair_mem_prod.mpr ⟨a,b⟩)⟩
  refine ⟨v',?_⟩
  rw [Capture.unique Q c.upper.reg.1.1 v' a]
  exact m
end MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
end
