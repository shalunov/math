import IU1772NumbersInterval
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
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
theorem site_powers (h : Hyp M D L) (z : CollectionZF M) :
    (∀ G : Set (P₀).Conditions, Generic P₀ G →
      let N := extension P₀ G
      Preserves M N ∧ ¬ Forbidden B P₀ G ∧ Spectrum N n t e) ∧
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
          Spectrum N n t e ∧ Universal N t (U.get G) ∧ Minimum N .unrestricted t {∅} ∧
          NoShort M N n ∧ Regular N n ∧ Regular N e ∧ OldClub M N e ∧
          Generic P₀ Gp ∧ Generic S₁ Gs ∧
          (∀ x, val S₁ Gs x = val Q G x) ∧ (∀ a ∈ M, Thin.Reads S₁ Gs N a) ∧
          (ChainCondition S₁ t → Preserves M N ∧ ¬ Forbidden B Q G) := by
  obtain ⟨p,b,bm,bk,r,rm,Ω,Γ,d,f,m,cl,q,U,u⟩ :=
    site_quotient d₀ hi lbl B hn ht hy h z
  obtain ⟨c,fs,_⟩ := bank_size d₀ hi lbl hn ht hy h
  have s : n ⊆ t := fun _ k => c.lower.rt.1.1.1 _ c.lower.nt _ k
  refine ⟨?_,_,bm,bk,_,rm,Ω,Γ,d,f,m,cl,q,U,?_⟩
  · intro G g
    have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
    have l := filterSet_mem_extension P₀ (B.basic.checkFragment P₀) g
    have a := interval d₀ hi lbl B h c g g l fs (site_closed d₀ hi lbl h)
      (stopped_cc d₀ hi lbl h c)
    exact ⟨(p _ g).1,(p _ g).2,spectrum (generic_space B g) (sub hn) (sub ht) s a⟩
  intro G g
  let Q := Prefix.stage d d.em
  have gp := projected d₀.space P₀ Q₀ d d.em (fun _ a => a) d.ord g
  have sub := ground_subset_extension Q (B.basic.checkFragment Q) g
  have l := front_mem d₀.space P₀ Q₀ d d.em B g
  have a := interval d₀ hi lbl B h c gp g l f cl q
  exact ⟨spectrum (generic_space B g) (sub hn) (sub ht) s a,u G g⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
