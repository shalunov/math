import IU1772ContinuumOutside
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers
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
theorem site_law (h : Hyp M D L) (z : CollectionZF M) :
    Height M ∧
    (∀ G : Set (P₀).Conditions, Generic P₀ G →
      let N := extension P₀ G
      Preserves M N ∧ ¬ Forbidden B P₀ G ∧ Law N n t e ∧ Next N n t ∧ Next N t e) ∧
    ∃ B₀ ∈ M, Book.Scheduled e (books M D₁ t) B₀ ∧
      ∃ R ∈ M, ∃ Ω Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
        let Q := Prefix.stage d d.em
        Fits M e Q.carrier ∧ (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
        ClosedAt Q n ∧ ChainCondition Q e ∧
        ∃ U : Code Q, ∀ G : Set Q.Conditions, ∀ g : Generic Q G,
          let N := extension Q G
          let gp := projected (Data.space d₀) P₀ Q₀ d d.em (fun _ a => a) d.ord g
          let m := graph_mem (Data.space d₀) Q.carrier_mem (P₀).carrier_mem
          let S₁ := slice P₀ Q B m gp
          Law N n t e ∧ Universal N t (U.get G) ∧ Minimum N .unrestricted t {∅} ∧
          NoShort M N n ∧ Regular N n ∧ Regular N e ∧ OldClub M N e ∧
          (ChainCondition S₁ t → Preserves M N ∧ ¬ Forbidden B Q G ∧ Next N n t ∧ Next N t e) := by
  obtain ⟨p,b,bm,bk,r,rm,Ω,Γ,d,f,m,cl,q,U,u⟩ :=
    site_powers d₀ hi lbl B hn ht hy h z
  obtain ⟨c,fs,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨_,_,nt,te⟩ := d₀.true_labels hi lbl
  refine ⟨height P₀ B z,?_,_,bm,bk,_,rm,Ω,Γ,d,f,m,cl,q,U,?_⟩
  · intro G g
    obtain ⟨a,l,w⟩ := p G g
    have k := law B z h c nt te fs (site_closed d₀ hi lbl h) (stopped_cc d₀ hi lbl h c) g w
    exact ⟨a,l,k,k.2.2.2 (thinning d₀ hi lbl g B h).1⟩
  intro G g
  obtain ⟨w,a,l,x,y,v,o,_,_,_,_,s⟩ := u G g
  have k := law B z h c nt te f cl q g w
  refine ⟨k,a,l,x,y,v,o,?_⟩
  intro j
  obtain ⟨p₁,w₁⟩ := s j
  exact ⟨p₁,w₁,k.2.2.2 ((reduces B h c nt te f cl q g).mp p₁)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
end
