import IU13BMountNearDuoSheetReaderJournalScene
import IU13BMountNearDuoSheetReaderPassageAdvance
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

variable {r₂ : Loom.GStarRound M}
structure Guarded (p₀ : Policy e₁ Clock νH) (I₀ E₀ d u R Z X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) : Prop extends Sitting p₀ I₀ E₀ d u R Z X f h₀ r₁ i where
  history : Journal p₀ f h₀ r₁.n i
  old : Recalled p₀ f X h₀ r₁ i
  rows : WideRows M X δ (M.app f W)

theorem guarded_at (rank : AllRanks e₁ L E₀) (sv : RuleSeven e₁)
    (now : Sitting p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i) (past : Journal p₀ f h₀ r₁.n i)
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ) :
    Guarded p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i :=
  ⟨now,past,recall_scene rank sv now past,image_wide_rows now.stage o v dm⟩

theorem carry_guarded_at (rank : AllRanks e₁ L E₀) (sv : RuleSeven e₁) (names : ExactNames e₁)
    (now : Guarded p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i)
    (o : M.Ordinal μ) (lev : levels M μ V) (dm : M.mem δ μ)
    (way : Passage p₀ I₀ E₀ d u R (M.app V μ) X P f h g h₀ r₁ i)
    (path : Returns e₁ d u R (M.app V μ) P h (M.app W d))
    (low : M.mem v (M.app g (M.app (M.app f W) i)))
    (reply : BothReplies p₀ h g r₁ i v ξ)
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀) :
    Retains p₀ f h g h₀ y r₁.n i ∧ Guarded p₀ I₀ E₀ d u R (M.app V μ) P h y r₂ k₀ :=
  ⟨way.retain ans,guarded_at rank sv (sit_next now.toSitting rank names way.next path way.step ans)
    (way.advance ans now.history low reply) o lev dm⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
