import IU13BMountNearDuoSheetReaderImageResume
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
theorem column_target
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f)
    (room : StageRoom M δ θ μ V X)
    (td : M.mem τ δ) (bx : M.mem B X) (wb : WideRank M X τ B)
    (ax : M.mem A X) (col : Column M B c z K y A)
    (step : Elementary M X P g) (tp : M.isTrans P)
    (hit : M.mem v (M.app g A)) :
    M.mem v (M.app g (M.app f (M.app W δ))) := by
  have m := stage.cut
  have stock := stage.kit
  have chain := lift_rankchain m.arrow m.source m.target stock.stock.dx stock.stages stock.rank
    (rank_chain a₁.inc a₁.stages)
  rw [stage.fix] at chain
  obtain ⟨L,lr,val,_⟩ := chain.1 _ td
  obtain ⟨read,_,_⟩ := image_wide_rows stage room.cm.1.1 room.lev room.dm _ td _ bx wb
  have eq := val.read.symm.trans read.read
  rw [eq] at lr
  have rank := (m.arrow.1.2 _ stock.rank).1
  have trans := m.arrow.map_trans m.target stock.rank (a₁.stages.trans a₁.inc.1.1 (at_top _ _))
  have sub : M.sub A (M.app f (M.app W δ)) := fun _ ha => trans _ lr _ ((col _).mp ha).1
  exact (step.sub_iff m.target tp ax rank).mpr sub _ hit
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

