import IU13BMountNearDuoSheetReaderMovingStage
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
def ReducedTurn (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table d μ V X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) :=
  MovingStage M δ W d (M.app V μ) X f ∧ ImageTurn p₀ I₀ E₀ f h₀ r₁ ∧
  M.mem d i ∧ M.mem i δ ∧ M.atPair (M.app f e₁.atoms.domain) r₁.u i ∧
  FileAt p₀ I₀ E₀ Γ Catalog Table X f h₀ r₁.n i ∧ r₁.n ≠ M.empty

theorem reduced_turn_iff (names : ExactNames e₁) (sv : RuleSeven e₁)
    (rank : AllRanks e₁ L E₀)
    (start : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P g)
    (room : StageRoom M δ θ μ V P)
    (data : PadData e₁ Γ νH Catalog Table (M.app V μ)) :
    ReducedTurn p₀ I₀ E₀ Γ Catalog Table d μ V X f h₀ r₁ i ↔
      InPlay p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i := by
  constructor
  · rintro ⟨test,turn,di,id,dom,log,nz⟩
    obtain ⟨stage,space⟩ := (moving_stage_iff start room).mp test
    have k := stage.kit
    have bound : M.mem i (M.app f δ) := by rwa [stage.fix]
    have book := booked_return stage.returns k.stock.data k.stock.power k.under names turn dom bound
    obtain ⟨low,empty⟩ := sit_all stage.cut k.stock rank turn dom bound
    have sit : Sitting p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i :=
      ⟨stage,turn,book,di,low,empty⟩
    have entries : Journal p₀ f h₀ r₁.n i := by
      intro j jn
      obtain ⟨r,slot,_⟩ := log _ jn
      exact ⟨r,slot⟩
    have now := guarded_at rank sv sit entries room.cm.1.1 room.lev room.dm
    refine ⟨data,⟨now,space,?_⟩,log,nz⟩
    intro j jn
    obtain ⟨r,slot,ξ,_,_,_,_,_,stamp,_,cut⟩ := log _ jn
    exact ⟨r,slot,ξ,(ord_mem a₁.inc.1.1 id).1 _ cut.upper _ cut.between,stamp⟩
  intro live
  have now := live.turn.valid
  exact ⟨(moving_stage_iff start room).mpr ⟨now.stage,live.turn.room⟩,now.move,now.older,
    now.book.below,now.book.image.2.1,live.log,live.played⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

