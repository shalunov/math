import IU13BMountNearDuoSheetReaderTags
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
theorem ground_tags (wood : Woodin M δ) (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (tr : M.isTrans Z) (sub : M.sub (M.app W δ) Z)
    (kw : M.mem k M.omega) (pr : ProgramAt a₁ (M.succ k) c Require) :
    Tags M Z E₀ e₁.atoms.domain e₁.atoms.arity e₁.payload δ (M.succ (M.succ k))
      (M.app a₁.enc M.empty) (M.app a₁.enc M.one) (operand a₁ (M.succ k)) c := by
  intro u ue d dd ud ua τ td ina B _ pay
  have val := map_at e₁.pm pay
  subst B
  have ut := (pair_domain e₁.dm ud).1
  obtain ⟨_,all,_,β,g,_,_,bt,db,gm,_,_,gt⟩ := rank.exact ue
  have sw := M.laws.infinity.1.2 _ kw
  have moves := all β bt db _ _ _ ud sw ua gm gt
  have low := a₁.inc.1.1.1 _ dd _ td
  have reg := actual_inaccessible a₁.inc a₁.stages tr sub low ina
  have small := a₁.stages.mono a₁.inc.1.1 (below_top dd) td _ (small_operand stable low reg sw)
  obtain ⟨x,cut⟩ := make_short wood ut ud ua kw gt
  exact cut.2.2.2.2.1 _ (in_short pr bt db gm gt kw ut ud ua cut small moves)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
