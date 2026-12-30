import IU13BMountNearDuoSheetSlice
import IU13BMountPolicyCodeCutRead
import IU13BMountPolicyCodeCutTarget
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

def Diagram (N : ZFCModel.{0}) (U Ω A B Y j d ρ L l r : N.obj) :=
  ElementaryAt N U Ω A Y j ∧ N.isTrans Y ∧ N.isTrans L ∧ N.sub ρ L ∧ N.mem d ρ ∧
    (∀ i, N.mem i d → N.atPair j i i) ∧
    (∃ D, N.mem D Y ∧ N.atPair j d D ∧ N.sub ρ D) ∧
    (∀ g, N.mem g U → N.Map g Ω ρ → N.mem g Y) ∧
    N.Map l d d ∧ N.Map r d d ∧
    (∃ s, N.mem s Y ∧ ∃ t, N.mem t Y ∧ N.atPair j l s ∧ N.atPair j r t ∧
      ∀ x, N.mem x ρ → ∀ y, N.mem y ρ → ∃ a, N.mem a ρ ∧ N.atPair s a x ∧ N.atPair t a y) ∧
    ∃ I, N.mem I A ∧ ∃ g, N.mem g A ∧ ∃ J, N.mem J Y ∧ ∃ h, N.mem h Y ∧
      N.sub I d ∧ N.Map g I B ∧ N.atPair j I J ∧ N.atPair j g h ∧
      ∀ x, N.mem x L → ∃ i, N.mem i ρ ∧ N.mem i J ∧ N.atPair h i x

theorem diagram_code (Ω A B Y j d ρ L l r : Nat) :
    Scope.codesIn (fun N U v => Diagram N U (v Ω) (v A) (v B) (v Y) (v j) (v d) (v ρ) (v L) (v l) (v r)) := by
  exact Scope.changeCode (Scope.ciAnd (ElementaryAt_code Ω A Y j)
    (Scope.ciAnd (trans_code Y)
    (Scope.ciAnd (trans_code L)
    (Scope.ciAnd (Scope.ciSub ρ L)
    (Scope.ciAnd (Scope.ciMem d ρ)
    (Scope.ciAnd (Scope.ciBall d (Scope.ciEntry (j+1) 0 0))
    (Scope.ciAnd (Scope.ciBex Y (Scope.ciAnd (Scope.ciEntry (j+1) (d+1) 0)
    (Scope.ciSub (ρ+1) 0)))
    (Scope.ciAnd (Scope.ciAll (Scope.ciImp (Scope.ciMap 0 (Ω+1) (ρ+1))
    (Scope.ciMem 0 (Y+1))))
    (Scope.ciAnd (Scope.ciMap l d d)
    (Scope.ciAnd (Scope.ciMap r d d)
    (Scope.ciAnd (Scope.ciBex Y (Scope.ciBex (Y+1) (Scope.ciAnd (Scope.ciEntry (j+2) (l+2) 1)
    (Scope.ciAnd (Scope.ciEntry (j+2) (r+2) 0)
    (Scope.ciBall (ρ+2) (Scope.ciBall (ρ+3) (Scope.ciBex (ρ+4) (Scope.ciAnd (Scope.ciEntry 4 0 2)
    (Scope.ciEntry 3 0 1)))))))))
    (Scope.ciBex A (Scope.ciBex (A+1) (Scope.ciBex (Y+2) (Scope.ciBex (Y+3) (Scope.ciAnd (Scope.ciSub 3 (d+4))
    (Scope.ciAnd (Scope.ciMap 2 3 (B+4))
    (Scope.ciAnd (Scope.ciEntry (j+4) 3 1)
    (Scope.ciAnd (Scope.ciEntry (j+4) 2 0)
    (Scope.ciBall (L+4) (Scope.ciBex (ρ+5) (Scope.ciAnd (Scope.ciMem 0 3)
    (Scope.ciEntry 2 0 1))))))))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
