import IU13BMountNearDuoSheetReaderPadLists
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

structure StageRoom (M : ZFCModel.{0}) (δ θ μ V X : M.obj) : Prop where
  cm : M.Cofinality μ μ
  lev : levels M μ V
  above : M.mem θ μ
  dm : M.mem δ μ
  work : LocalStage M X
  cut : Cut.LocalStock M X
  choice : ∀ i, M.mem i δ → Los.Selects M X i
  shelter : Sheltered M X δ

theorem stage_room (now : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f)
    (cm : M.Cofinality μ μ) (lev : levels M μ V) (above : M.mem θ μ) (dm : M.mem δ μ)
    (lists : HasLists M X X) :
    StageRoom M δ θ μ V X := by
  have wm := cm.1.1.1 _ dm _ a₁.inc.2.1
  have old := initial_stock cm wm lev
  have m := now.cut
  have loc := old.toLocal.up m.arrow m.target
  have bd := (bounds_transfer m.arrow old.trans m.target old.nat).mp old.bounds
  have stock : Cut.LocalStock M X := ⟨old.toFragment.up m.arrow m.target,lists,
    Cut.finite_up lev cm.1.1 m.arrow m.target now.kit.stock.dx⟩
  exact ⟨cm,lev,above,dm,⟨loc,bd,lists⟩,stock,fun _ id =>
    Bank.ranks_select cm wm lev dm m.arrow m.target (by rwa [now.fix]),
    image_shelter a₁.inc a₁.stages cm.1.1 lev dm m.arrow m.target now.fix⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
