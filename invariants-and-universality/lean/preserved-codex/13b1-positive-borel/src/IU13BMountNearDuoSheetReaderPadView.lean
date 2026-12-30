import IU13BMountNearDuoSheetReaderPadStage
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

structure PadView (M : ZFCModel.{0}) (δ X i β C B K : M.obj) : Prop where
  ib : M.mem i β
  bd : M.mem β δ
  ina : RankInaccessibleAt M X β
  cx : M.mem C X
  bx : M.mem B X
  wc : WideRank M X β C
  wb : WideRank M X i B
  ck : M.mem C K
  inside : M.sub C K

theorem Guarded.view (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (wood : Woodin M δ) : ∃ β C B, PadView M δ X i β C B (M.app f (M.app W δ)) := by
  have k := now.stage.kit
  have m := now.stage.cut
  obtain ⟨β,bd,ib,ina,C,cx,wc,B,bx,wb⟩ := now.stage.pad_ranks wood _ now.book.below
  have chain := lift_rankchain m.arrow m.source m.target k.stock.dx k.stages k.rank
    (rank_chain a₁.inc a₁.stages)
  rw [now.stage.fix] at chain
  obtain ⟨A,ak,va,_⟩ := chain.1 _ bd
  have eq := (now.rows _ bd _ cx wc).1.unique va.1
  subst A
  refine ⟨β,C,B,ib,bd,ina,cx,bx,wc,wb,ak,?_⟩
  have tr := (transport_local (trans_code 0) m.arrow m.source m.target 0
    (fun _ => M.app W δ) k.rank (fun _ _ => k.rank)).mp (a₁.stages.trans a₁.inc.1.1 (at_top _ _))
  exact tr _ ak

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
