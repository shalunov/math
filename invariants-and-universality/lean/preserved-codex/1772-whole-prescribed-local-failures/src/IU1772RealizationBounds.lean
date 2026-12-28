import IU1772RealizationStations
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

include lbl in
theorem every_stage (h : Hyp M D L) (d : Iteration A₀ n t e R B₀ Ω Γ)
    (jm : j ∈ M) (s : j ⊆ e) (ord : OrdinalSet j) :
    let Q := Prefix.stage d jm
    Fits M e Q.carrier ∧ ClosedAt Q n ∧ ChainCondition Q e ∧
      (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
      ∀ G : Set (Prefix.stage d d.em).Conditions, Generic (Prefix.stage d d.em) G →
        Generic Q (Prefix.trace Q (Prefix.stage d d.em) G) := by
  intro Q
  have W := d₀.space
  obtain ⟨c,_,_,_,u,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have g := ground_groups d₀ hi lbl h c hn ht hy
  have cc := groups_cc W c (stage_groups d h c (nt.2.1.1.1 _ nt.1 _ dn) hi te g (jm := jm) s ord)
  have a := (prefix_closed d₀ hi lbl hn ht hy h).2
  exact ⟨u.sub W d.em Q.carrier_mem (bounded d),Prefix.closure d h c a jm ord s,cc,
    fun _ x => stage_zero d dn (rn.1.1.sub dn) jm s x,
    fun _ p => Prefix.generic d jm (fun _ l => l) d.ord ord s p⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
end
