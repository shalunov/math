import IU13BMountNearDuoSheetReaderNumberingAt
import IU13BMountNearDuoSheetReaderNumberingFixed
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

theorem sitting_level (now : StageLevel p₀ I₀ E₀ d u R Z X f) (id : M.mem i δ) :
    M.mem i X ∧ M.mem (M.app (M.app f W) i) X ∧ M.isTrans (M.app (M.app f W) i) ∧
    Val M (M.app f W) i (M.app (M.app f W) i) := by
  have m := now.cut
  have k := now.kit
  have chain := lift_rankchain m.arrow m.source m.target k.stock.dx k.stages k.rank
    (rank_chain a₁.inc a₁.stages)
  have dx := (m.arrow.1.2 _ k.stock.dx).1
  rw [now.fix] at chain dx
  obtain ⟨L,lr,v,tr,_⟩ := chain.1 _ id
  rw [v.read]
  exact ⟨m.target _ dx _ id,m.target _ (m.arrow.1.2 _ k.rank).1 _ lr,tr,v⟩

theorem sitting_fixed (rank : AllRanks e₁ L E₀)
    (now : Sitting p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (arrow : Elementary M X P g) (tp : M.isTrans P)
    (fix : ∀ a, M.mem a i → M.app g a = a)
    (low : M.mem w (M.app (M.app f W) i)) : M.app g w = w := by
  obtain ⟨ix,bx,tr,_⟩ := sitting_level now.stage now.book.below
  exact numbering_fixed (sitting_numbered rank now) arrow now.stage.cut.target tp
    (ord_mem a₁.inc.1.1 now.book.below) ix tr bx fix low

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
