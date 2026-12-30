import IU13BMountNearDuoSheetReaderGroundShelter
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
theorem regular_at (h : Fragment M X) (bx : M.mem β X)
    (ina : RankInaccessibleAt M X β) (wb : M.mem M.omega β) :
    (∀ i, M.mem i β → M.mem (M.succ i) β) ∧ NoOmegaCofinal M X β := by
  have cf : NoOmegaCofinal M X β := by
    intro f fx fm co
    apply (ina.2.2 _ wb).1
    refine ⟨f,fx,fm,?_⟩
    intro x xb
    obtain ⟨i,iw,hit⟩ := co _ xb
    exact ⟨i,_,iw,(fm.2 _ iw).1,(fm.2 _ iw).2,hit⟩
  refine ⟨?_,cf⟩
  intro i ib
  rcases (M.mem_succ _ _).mp (rank_succ_le ina.1 ib) with yes|eq
  · exact yes
  obtain ⟨f,fx,fm,same⟩ := h.choice (fun _ c _ y => y = c) (equal M 5 2)
    _ h.nat _ bx _ (h.trans _ bx _ ib) (fun _ _ => ⟨i,ib,rfl⟩)
  exfalso
  apply cf _ fx fm
  intro x xb
  refine ⟨M.empty,M.laws.infinity.1.1,?_⟩
  rw [same _ M.laws.infinity.1.1]
  rw [←eq,M.mem_succ] at xb
  exact xb.symm
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
