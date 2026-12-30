import IU13BMountNearDuoSheetReaderWideLocal
import IU13BMountNearDuoSheetReaderTablesChoice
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
theorem paired_local (path : Returns e₁ τ w R Z P f L)
    (h : Local M X) (ls : HasLists M X X)
    (rank : PairRanks M δ d X P L ρ β C B) (lx : M.mem L X)
    (ld : M.sub ρ L) (td : M.mem τ d) :
    Local M C ∧ Bounds M C ∧ HasLists M C C := by
  obtain ⟨db,br,_,ia,_,_,_,_,ax,_⟩ := rank
  have wb := ia.1.1 _ (ia.1.1 _ db _ td) _ path.step.strong.2.1
  exact wide_local h ls (h.trans _ lx _ (ld _ br)) ia wb ax

theorem prior_local (env : Envelope a₁ α ρ d T j f U μ V P' f') (dt : M.mem δ θ) :
    Local M P' ∧ HasLists M P' P' := by
  have wm := env.cf.1.1.1 _ env.above _ (a₁.ord.1 _ dt _ a₁.inc.2.1)
  have src := initial_stock env.cf wm env.lev
  exact ⟨src.toLocal.up env.arrow env.trans,(Cut.target_stock env dt).lists⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
