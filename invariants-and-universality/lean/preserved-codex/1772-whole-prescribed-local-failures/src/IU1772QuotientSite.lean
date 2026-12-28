import IU1772QuotientRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve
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
local notation "Ψ" => enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
include lbl B in
theorem site_quotient (h : Hyp M D L) (z : CollectionZF M) :
    (∀ G : Set (P₀).Conditions, Generic P₀ G →
      Preserves M (extension P₀ G) ∧ ¬ Forbidden B P₀ G) ∧
    ∃ B₀ ∈ M, Book.Scheduled e (books M D₁ t) B₀ ∧
      ∃ R ∈ M, ∃ Ω Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
        let Q := Prefix.stage d d.em
        Fits M e Q.carrier ∧ (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
        ClosedAt Q n ∧ ChainCondition Q e ∧
        ∃ U : Code Q, ∀ G : Set Q.Conditions, ∀ g : Generic Q G,
          let N := extension Q G
          let Gp := front (Data.space d₀) P₀ Q₀ (baseFilter A₀ Q G)
          let gp := projected (Data.space d₀) P₀ Q₀ d d.em (fun _ a => a) d.ord g
          let m := graph_mem (Data.space d₀) Q.carrier_mem (P₀).carrier_mem
          let S₁ := slice P₀ Q B m gp
          let Gs := rest P₀ Q B m gp G
          Universal N t (U.get G) ∧ Minimum N .unrestricted t {∅} ∧
          NoShort M N n ∧ Regular N n ∧ Regular N e ∧ OldClub M N e ∧
          Generic P₀ Gp ∧ Generic S₁ Gs ∧
          (∀ x, val S₁ Gs x = val Q G x) ∧ (∀ a ∈ M, Thin.Reads S₁ Gs N a) ∧
          (ChainCondition S₁ t → Preserves M N ∧ ¬ Forbidden B Q G) := by
  obtain ⟨p,b,bm,bk,r,rm,Ω,Γ,d,f,m,cl,q,U,u⟩ :=
    site_preservation d₀ hi lbl B hn ht hy h z
  refine ⟨p,_,bm,bk,_,rm,Ω,Γ,d,f,m,cl,q,U,?_⟩
  intro G g
  obtain ⟨a,w,l,v,y,o,_⟩ := u G g
  obtain ⟨c,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨dn,_,nt,te⟩ := d₀.true_labels hi lbl
  let Q := Prefix.stage d d.em
  have gp := projected d₀.space P₀ Q₀ d d.em (fun _ a => a) d.ord g
  have rt := (thinning d₀ hi lbl gp B h).1
  have proj := projection d₀.space P₀ Q₀ d d.em (fun _ a => a) d.ord (H := G)
  have m₁ := graph_mem d₀.space Q.carrier_mem (P₀).carrier_mem
  exact ⟨a,w,l,v,y,o,at_site P₀ Q B m₁ gp g proj rt dn h c nt te f cl q⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
end
