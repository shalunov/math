import IU13BMountNearDuoSheetReaderArmed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
def Prepared (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (Tree Clock Γ νH : M.obj) :=
  ∃ Sub H C, ∃ e : Equipped a₁ Tree Sub H C, ExactNames e ∧ ∃ p : Policy e Clock νH, ∃ I₀ E₀ L,
    AllRanks e L E₀ ∧
    OrderedPolicy p I₀ Γ ∧ Preferred p I₀ E₀ ∧ (∀ u, M.mem u E₀ → Placed e u) ∧
    FirstRound p I₀ E₀ ∧ Armed p I₀ E₀ ∧
    (∀ h r, Turn p h r → M.mem (ready M h) I₀ → Everywhere e r.u) ∧
    Transfers p I₀ E₀ Γ ∧ Advances p I₀ E₀ Γ

theorem prepare_run (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (clk : NativeGstar.GStarBinaryClock M Clock) (alt : ExtendedPolicy a₁ Tree Clock Γ νH) :
    Prepared a₁ Tree Clock Γ νH := by
  obtain ⟨_,_,_,e,names,p,I₀,pol,first,all,old⟩ := alt
  obtain ⟨L,E₀,rank,pref⟩ := precise pol all
  have accept : ∀ u, M.mem u E₀ → Placed e u := fun _ acc => (rank.exact acc).2.2
  have init := first_round cf dt pref first
  have later := transfers pref old
  exact ⟨_,_,_,e,names,p,I₀,E₀,L,rank,pol,pref,accept,init,armed cf rank names clk dt pol.seven accept init,
    all,later,advances dt pol.seven accept later⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
