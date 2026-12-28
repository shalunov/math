import IU1772CompatUnion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles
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
theorem continued_cc (h : Hyp M D L) (z : CollectionZF M) :
    ChainCondition P₀ e ∧
    ∃ B₀ ∈ M, Book.Scheduled e (books M D₁ t) B₀ ∧
      ∃ R ∈ M, ∃ Ω Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
        let Q := Prefix.stage d d.em
        Fits M e Q.carrier ∧ (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
        ClosedAt Q n ∧ ChainCondition Q e ∧
        (∀ j, ∀ jm : j ∈ M, j ⊆ e → OrdinalSet j → ChainCondition (Prefix.stage d jm) e) ∧
        ∃ H U : Code Q, ReadsTable Q (pull M (prod t t) Q.carrier H₀) H ∧
          (∀ G : Set Q.Conditions, Generic Q G → U.get G = openGraph t (H.get G) ∧
            Simple t (U.get G)) ∧
          (∀ A : Code Q, ∃ K ∈ books M Q.carrier t, ∃ j ∈ e, pair j K ∈ B₀ ∧
            ∃ Z : Code Q, ∀ G : Set Q.Conditions, Generic Q G → Simple t (A.get G) →
              Decodes Q t K G (A.get G) ∧
              Relative.Induced (extension Q G) t (A.get G) t (U.get G) (Z.get G)) := by
  obtain ⟨b,bm,bk,r,rm,Ω,Γ,d,f,m,cl,H,U,rh,ru,all⟩ := roster d₀ hi lbl B hn ht hy h z
  obtain ⟨c,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨dn,_,nt,te⟩ := d₀.true_labels hi lbl
  have u := ground_groups d₀ hi lbl h c hn ht hy
  have cc (j) (jm : j ∈ M) (sub : j ⊆ e) (o : OrdinalSet j) :=
    groups_cc d₀.space c (stage_groups d h c (nt.2.1.1.1 _ nt.1 _ dn) hi te u (jm := jm) sub o)
  have q := cc e d.em (fun _ a => a) d.ord
  exact ⟨stopped_cc d₀ hi lbl h c,_,bm,bk,_,rm,Ω,Γ,d,f,m,cl,q,cc,H,U,rh,ru,all q⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
end
