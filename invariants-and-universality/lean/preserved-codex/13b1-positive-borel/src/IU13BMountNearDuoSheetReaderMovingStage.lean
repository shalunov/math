import IU13BMountNearDuoSheetReaderPlayElementary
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
def MovingStage (M : ZFCModel.{0}) (δ W d Z X f : M.obj) :=
  Elementary M Z X f ∧ M.isTrans X ∧
  (∀ a, M.mem a (M.app W d) → M.app f a = a) ∧
  M.app f δ = δ ∧ M.sub (M.app f (M.app W δ)) (M.app W δ) ∧ HasLists M X X

theorem moving_stage_iff
    (start : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P g)
    (room : StageRoom M δ θ μ V P) :
    MovingStage M δ W d (M.app V μ) X f ↔
    StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f ∧ StageRoom M δ θ μ V X := by
  constructor
  · rintro ⟨el,tx,fixed,eq,sub,lists⟩
    have m := start.cut
    have cut : AtCut e₁ d u R (M.app V μ) X f :=
      ⟨el,m.source,tx,m.below,m.strong,m.rank,fixed,m.rx,m.ux,m.types,m.dom,m.arity,m.pay,
        m.high,m.cap,m.subtype⟩
    have stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f := ⟨start.kit,cut,eq,sub⟩
    exact ⟨stage,stage_room stage room.cm room.lev room.above room.dm lists⟩
  rintro ⟨stage,work⟩
  exact ⟨stage.cut.arrow,stage.cut.target,stage.cut.fixed,stage.fix,stage.small,work.work.lists⟩

theorem code_moving_stage (ok : DefaultEmpty M) (δ W d Z : M.obj) (i j : Nat) :
    CodeWith M (fun s => MovingStage M δ W d Z (s i) (s j)) := by
  unfold MovingStage HasLists
  apply CodeWith.both (element_terms ok (param_fixed M Z) (param_var M i) (param_var M j))
  playcode ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

