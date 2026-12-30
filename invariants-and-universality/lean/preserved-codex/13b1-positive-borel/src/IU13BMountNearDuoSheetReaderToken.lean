import IU13BMountNearDuoSheetReaderBound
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
theorem reply_low (cmp : OddComparison e νH k X s t u i x τ w g h)
    (inc : Inaccessible M d) (dd : M.mem d δ) (td : M.mem τ d) :
    M.mem w (M.app W d) := by
  have small := language_low a₀ inc dd td (show LanguageRow a₀ (M.succ (M.succ k)) τ
    (M.app e.lang w) from e.langs _ _ _ cmp.ready cmp.dom cmp.arity)
    (show M.sub (M.app e.payload w) (M.app e.lang w) from
      fun z hz => ((cmp.lowerTruth z).mp hz).1)
  have kw := (pair_domain e.ar cmp.arity).2
  obtain ⟨L,lev⟩ := a₀.stages.restrict a₀.inc.1.1 dd
  have over := a₀.stages.ordinals a₀.inc.1.1 (below_top dd) _ td
  have kn := a₀.stages.ordinals a₀.inc.1.1 (below_top dd) _ (inc.1.1.1 _ inc.2.1 _ kw)
  have eq : w = M.ordered τ (M.ordered (M.succ (M.succ k)) (M.app e.payload w)) := cmp.issued
  rw [eq]
  rw [a₀.stages.agree lev a₀.inc.1.1 (below_top dd) (at_top _ _)] at small over kn ⊢
  have pair {v b : M.obj} := Rule5.rank_limit_closed_ordered (x := v) (y := b)
    lev inc.1.1 (Rule5.inaccessible_no_last_rank inc)
  exact pair over (pair kn small)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
