import IU1772LocalminForce
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat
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
theorem continued_minimum (h : Hyp M D L) (z : CollectionZF M) :
    ChainCondition P₀ e ∧
    ∃ B₀ ∈ M, Book.Scheduled e (books M D₁ t) B₀ ∧
      ∃ R ∈ M, ∃ Ω Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
        let Q := Prefix.stage d d.em
        Fits M e Q.carrier ∧ (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
        ClosedAt Q n ∧ ChainCondition Q e ∧
        (∀ j, ∀ jm : j ∈ M, j ⊆ e → OrdinalSet j → ChainCondition (Prefix.stage d jm) e) ∧
        ∃ H U : Code Q, ReadsTable Q (pull M (prod t t) Q.carrier H₀) H ∧
          ∀ G : Set Q.Conditions, Generic Q G →
            let N := extension Q G
            let b := singleton_mem (ground_space Q B) (empty_mem (ground_space Q B) ht)
            let T := Code.old B Q ht
            let I := Code.old B Q b
            U.get G = openGraph t (H.get G) ∧ Universal N t (U.get G) ∧
            Minimum N .unrestricted t {∅} ∧
            CodedMinimum B G .unrestricted T I ∧
            ∃ p ∈ G, Force Q p (Code.args T I) (minCode (ground_space Q B) .unrestricted) := by
  obtain ⟨p,b,bm,bk,r,rm,Ω,Γ,d,f,m,cl,q,l,H,U,rh,ru,all⟩ :=
    continued_cc d₀ hi lbl B hn ht hy h z
  refine ⟨p,_,bm,bk,_,rm,Ω,Γ,d,f,m,cl,q,l,H,U,rh,?_⟩
  intro G g
  obtain ⟨a,v⟩ := ru G g
  have u := read_all U v (by
    intro A s
    obtain ⟨_,_,_,_,_,Z,j⟩ := all A
    exact ⟨Z,(j G g s).2⟩)
  exact ⟨a,u,for_one B ht g (H := U) u⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
end
