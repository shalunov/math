import IU13BMountNearDuoSheetReaderCodeAdvance
import IU13BMountNearDuoSheetReaderJoinedEven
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
def JointMove (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ i models labels charts : M.obj) (r : Loom.GStarRound M)
    (P F H N g h v ξ models' labels' charts' : M.obj) :=
  Charted p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ i models labels charts r ∧
  (∃ U, JoinedOdd p₀ Z X f h₀ models labels charts i P F U r ∧ M.sub U H) ∧
  JoinedEven M δ Z X f P N g h i ξ ∧
  BothReplies p₀ h g r i v ξ ∧
  MovingStage M δ W d Z P F ∧ M.mem i ξ ∧ M.mem ξ δ ∧
  M.Map H r.k (M.app F Γ) ∧ M.mem (M.ordered (M.ordered r.s r.t) H) (M.app F Tree) ∧
  (∃ x y, Returned e₁ F Catalog r.k r.s r.t H i x y ξ v) ∧
  Appended M models models' r.n P ∧ Appended M labels labels' r.n H ∧ Appended M charts charts' r.n F

theorem code_joint (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ : M.obj) (X f h₀ i models labels charts n l k t u w a s P F H N g h v ξ models' labels' charts' : Nat) :
    CodeWith M (fun q => JointMove p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (q X) (q f) (q h₀) (q i) (q models) (q labels) (q charts) ⟨q n,q l,q k,q t,q u,q w,q a,q s⟩ (q P) (q F) (q H) (q N) (q g) (q h) (q v) (q ξ) (q models') (q labels') (q charts')) := by
  unfold JointMove Appended
  apply CodeWith.both (code_charted ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ i models labels charts n l k t u w a s)
  apply CodeWith.both
  · apply CodeWith.some
    apply CodeWith.both
    · apply code_joined ok p₀ Z
    playcode ok
  apply CodeWith.both (code_even ok a₁.inc.1.1 Z X f P N g h i ξ)
  apply CodeWith.both (code_both_replies ok p₀ h g n l k t u w a s i v ξ)
  apply CodeWith.both (code_moving_stage ok δ W d Z P F)
  playcode ok
  all_goals apply code_returned ok e₁ Catalog
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

