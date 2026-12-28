import IU1772RealizationUniversality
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
include lbl B in
theorem isolated_law (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ) :
    let Q := Prefix.stage d d.em
    ∀ G : Set Q.Conditions, ∀ g : Generic Q G,
      let N := extension Q G
      let gp := projected (Data.space d₀) P₀ Q₀ d d.em (fun _ a => a) d.ord g
      let m := graph_mem (Data.space d₀) Q.carrier_mem (P₀).carrier_mem
      let S₁ := slice P₀ Q B m gp
      let Gs := rest P₀ Q B m gp G
      Law N n t e ∧ SingularLaw N ∧ NoShort M N n ∧ Regular N n ∧ Regular N e ∧ OldClub M N e ∧
      (Preserves M N ↔ ¬ Below N t n) ∧ ((¬ Forbidden B Q G) ↔ ¬ Below N t n) ∧
      Generic S₁ Gs ∧ (∀ x, val S₁ Gs x = val Q G x) ∧ (∀ a ∈ M, Thin.Reads S₁ Gs N a) ∧
      (ChainCondition S₁ t → Preserves M N ∧ ¬ Forbidden B Q G ∧ Next N n t ∧ Next N t e) := by
  intro Q G g N gp m S₁ Gs
  obtain ⟨c,_,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨dn,_,nt,te⟩ := d₀.true_labels hi lbl
  obtain ⟨f,cl,q,_⟩ := every_stage d₀ hi lbl hn ht hy h d d.em (fun _ a => a) d.ord
  have sub := ground_subset_extension Q (B.basic.checkFragment Q) g
  have l := front_mem d₀.space P₀ Q₀ d d.em B g
  have a := Numbers.interval d₀ hi lbl B h c gp g l f cl q
  have s : n ⊆ t := fun _ k => c.lower.rt.1.1.1 _ c.lower.nt _ k
  have w := spectrum (generic_space B g) (sub hn) (sub ht) s a
  have k := Continuum.law B z h c nt te f cl q g w
  have j := collapse_iff B h c nt g
  obtain ⟨ns,rn,re,oc⟩ := ends B c f cl q g
  have rt := (thinning d₀ hi lbl gp B h).1
  have proj := Quotient.projection d₀.space P₀ Q₀ d d.em (fun _ a => a) d.ord (H := G)
  obtain ⟨_,gs,v,r,u⟩ := at_site P₀ Q B m gp g proj rt dn h c nt te f cl q
  refine ⟨k,singulars B z h c nt te f cl q g k,ns,rn,re,oc,
    (reduces B h c nt te f cl q g).trans j,(forbidden_iff B h c nt te f cl q g).trans j,gs,v,r,?_⟩
  intro cc
  obtain ⟨a₁,a₂⟩ := u cc
  exact ⟨a₁,a₂,k.2.2.2 ((reduces B h c nt te f cl q g).mp a₁)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
end
