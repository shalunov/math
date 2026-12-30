import IU13BMountNearDuoSheetReaderReturnTests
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
def BasedSource (e₁ : Equipped a₁ Tree Subtype High Cap) (Γ Catalog d Z τ₀ w₀ P j k s t w τ H : M.obj) :=
  (j = M.empty ∧ k = M.empty ∧ s = M.empty ∧ t = M.empty ∧ w = w₀ ∧ τ = τ₀ ∧
    P = Z ∧ H = M.empty) ∨
  (j ≠ M.empty ∧ ∃ F i x y, MovingStage M δ W d Z P F ∧ M.mem d τ ∧
    M.Map H k (M.app F Γ) ∧ M.mem (M.ordered (M.ordered s t) H) (M.app F Tree) ∧
    Returned e₁ F Catalog k s t H i x y τ w)

macro "basecode " ok:ident : tactic => `(tactic|
  repeat' first
  | assumption
  | apply code_moving_stage $ok
  | apply code_returned $ok
  | apply CodeWith.both
  | apply CodeWith.iff
  | apply CodeWith.either
  | apply CodeWith.neg
  | apply CodeWith.imp
  | apply CodeWith.some
  | apply CodeWith.every
  | apply TermWith.graph
  | apply TermWith.atPair
  | apply TermWith.sub
  | apply TermWith.trans
  | apply TermWith.ordinal
  | apply TermWith.mem
  | apply TermWith.eq
  | apply code_constant
  | apply param_var
  | apply param_fixed
  | apply TermWith.app $ok
  | apply TermWith.succ
  | apply TermWith.ordered
  | apply TermWith.power
  | apply TermWith.pair
  | apply TermWith.union)
theorem code_based (ok : DefaultEmpty M) (e₁ : Equipped a₁ Tree Subtype High Cap)
    (Γ Catalog d Z τ₀ w₀ : M.obj) (P j k s t w τ H : Nat) :
    CodeWith M (fun q => BasedSource e₁ Γ Catalog d Z τ₀ w₀ (q P) (q j) (q k)
      (q s) (q t) (q w) (q τ) (q H)) := by
  unfold BasedSource
  basecode ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
