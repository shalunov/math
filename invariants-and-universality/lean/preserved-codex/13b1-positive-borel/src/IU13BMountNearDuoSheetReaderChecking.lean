import IU13BMountNearDuoSheetReaderArmed
import IU13BMountPolicyCodeCouple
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

def Checking (N : ZFCModel.{0}) (U δ d Ω Zero One Var Stamp PowerP Child Masks EncName namedδ q n A y : N.obj) :=
  ∃ t, N.mem t U ∧
    (∀ i, N.mem i q → ∀ x, N.mem x U → N.atPair A i x → Scope.Retained N U Stamp Zero One t i x) ∧
    Scope.Retained N U Stamp Zero One t q y ∧
    Scope.BoundMove N U Ω Zero One Zero Var Stamp t n d PowerP Child Masks EncName namedδ δ

theorem checking_code (δ d Ω Zero One Var Stamp PowerP Child Masks EncName namedδ q n A y : Nat) :
    Scope.codesIn (fun N U r => Checking N U (r δ) (r d) (r Ω) (r Zero) (r One) (r Var) (r Stamp) (r PowerP) (r Child) (r Masks) (r EncName) (r namedδ) (r q) (r n) (r A) (r y)) := by
  exact Scope.changeCode (Scope.ciSome (Scope.ciAnd (Scope.ciBall (q+1) (Scope.ciAll (Scope.ciImp (Scope.ciEntry (A+3) 1 0)
    (Scope.Retained_code (Stamp+3) (Zero+3) (One+3) 2 1 0))))
    (Scope.ciAnd (Scope.Retained_code (Stamp+1) (Zero+1) (One+1) 0 (q+1) (y+1))
    (Scope.BoundMove_code (Ω+1) (Zero+1) (One+1) (Zero+1) (Var+1) (Stamp+1) 0 (n+1) (d+1) (PowerP+1) (Child+1) (Masks+1) (EncName+1) (namedδ+1) (δ+1))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
