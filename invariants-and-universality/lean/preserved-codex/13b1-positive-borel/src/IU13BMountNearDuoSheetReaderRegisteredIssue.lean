import IU13BMountNearDuoSheetReaderAgreementTests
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
def RegisteredIssue (N : ZFCModel.{0}) (U Ω δ A B z d w Codes ar p b K D ξ : N.obj) :=
  ∃ ρ, N.mem ρ δ ∧ ∃ L, N.mem L U ∧ ∃ Y, N.mem Y U ∧ ∃ j, N.mem j U ∧
    ∃ l, N.mem l A ∧ ∃ t, N.mem t A ∧ ∃ R, N.mem R A ∧ ∃ J, N.mem J Y ∧
      N.mem z ρ ∧ N.mem w L ∧ Diagram N U Ω A B Y j d ρ L l t ∧ N.atPair j R J ∧
      N.mem w J ∧ Link N Codes d ar p b K D R ∧ Encloses N U Ω ρ L ∧ N.mem ξ ρ ∧
      AgreementTests N U δ A d j L ρ ξ

theorem registered_issue_code (Ω δ A B z d w Codes ar p b K D ξ : Nat) :
    Scope.codesIn (fun N U r => RegisteredIssue N U (r Ω) (r δ) (r A) (r B) (r z) (r d) (r w) (r Codes) (r ar) (r p) (r b) (r K) (r D) (r ξ)) := by
  exact Scope.changeCode (Scope.ciBex δ (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciBex (A+4) (Scope.ciBex (A+5) (Scope.ciBex (A+6) (Scope.ciBex 4 (Scope.ciAnd (Scope.ciMem (z+8) 7)
    (Scope.ciAnd (Scope.ciMem (w+8) 6)
    (Scope.ciAnd (diagram_code (Ω+8) (A+8) (B+8) 5 4 (d+8) 7 6 3 2)
    (Scope.ciAnd (Scope.ciEntry 4 1 0)
    (Scope.ciAnd (Scope.ciMem (w+8) 0)
    (Scope.ciAnd (link_code (Codes+8) (d+8) (ar+8) (p+8) (b+8) (K+8) (D+8) 1)
    (Scope.ciAnd (encloses_code (Ω+8) 7 6) (Scope.ciAnd (Scope.ciMem (ξ+8) 7)
    (agreementTests_code (δ+8) (A+8) (d+8) 4 6 7 (ξ+8)))))))))))))))))) (fun _ _ _ => Iff.rfl)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

