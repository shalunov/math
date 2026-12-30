import IU13BMountNearDuoSheetReaderPlayLevels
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
def ClosureClauses (M : ZFCModel.{0}) (n X Y U V H : M.obj) :=
  (∀ i j, M.mem i n → M.mem j n → ∀ D E,
    ((Large.atom M U D i j True ∧ Large.atom M V E i j True) ∨
     (Large.atom M U D i j False ∧ Large.atom M V E i j False)) → M.atPair H D E) ∧
  (∀ D E, M.atPair H D E → ∀ P Q, Large.minus M U D P → Large.minus M V E Q → M.atPair H P Q) ∧
  (∀ D E P Q, M.atPair H D E → M.atPair H P Q →
    ∀ L R, Large.meet M D P L → Large.meet M E Q R → M.atPair H L R) ∧
  (∀ i, M.mem i n → ∀ D E, M.atPair H D E → ∀ P Q,
    Large.project M n X D i P → Large.project M n Y E i Q → M.atPair H P Q)

theorem code_closed (ok : DefaultEmpty M) (n X Y U V H : Nat) :
    CodeWith M (fun r => Large.Closed M (r n) (r X) (r Y) (r U) (r V) (r H)) := by
  have clauses : CodeWith M (fun r => ClosureClauses M (r n) (r X) (r Y) (r U) (r V) (r H)) := by
    unfold ClosureClauses Large.atom Large.minus Large.meet Large.project Large.column
    playcode ok
  exact clauses.congr fun _ => ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩, fun k => ⟨k.atoms,k.neg,k.conj,k.some⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

