import IU13BMountNearDuoSheetReaderSwitchedRoom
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
variable {N : M.obj}

theorem after_old
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f)
    (room : StageRoom M δ θ μ V X) (issuer : LocalStage M P)
    (dt : M.mem d τ) (td : M.mem τ δ) (rd : M.mem ρ δ)
    (rest : M.sub K (M.app W δ))
    (encl : Encloses M P M.omega ρ L) (lp : M.mem L P)
    (arrow : RelativeMap M C B Y j τ ρ L l t)
    (land : Landed M X P C Y j τ ρ K l t L N g)
    (bx : M.mem B X) (wb : WideRank M X τ B)
    (ax : M.mem A X) (col : Column M B c z U y A)
    (hit : M.mem v (M.app g A)) :
    ∃ h, StageLevel p₀ I₀ E₀ d u R (M.app V μ) N h ∧
      StageRoom M δ θ μ V N ∧
      (∀ a, M.mem a (M.app V μ) → M.app h a = M.app g (M.app f a)) ∧
      M.mem v (M.app h (M.app W δ)) := by
  have ot := ord_mem a₁.inc.1.1 td
  obtain ⟨h,m,comp⟩ := join_cut stage.cut room.cm room.lev room.dm dt ot land.arrow land.trans land.fixed
  have wt := ot.1 _ dt _ stage.cut.strong.2.1
  have wr := (ord_mem a₁.inc.1.1 rd).1 _ arrow.above _ wt
  obtain ⟨next,_⟩ := next_level stage m comp rest wr td rd land
  refine ⟨h,next,switched_room issuer room next encl lp arrow land wt,comp,?_⟩
  rw [comp _ stage.kit.rank]
  exact column_target stage room td bx wb ax col land.arrow land.trans hit
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

