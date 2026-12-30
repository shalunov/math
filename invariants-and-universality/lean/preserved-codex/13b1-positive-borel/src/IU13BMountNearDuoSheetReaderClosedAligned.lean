import IU13BMountNearDuoSheetReaderEncloses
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

def ClosedAligned (N : ZFCModel.{0}) (U Ω δ A B z d u i p b K D : N.obj) :=
  ∃ ρ, N.mem ρ δ ∧ ∃ L, N.mem L U ∧ ∃ Y, N.mem Y U ∧ ∃ j, N.mem j U ∧
    ∃ l, N.mem l A ∧ ∃ t, N.mem t A ∧ ∃ R, N.mem R A ∧ ∃ J, N.mem J Y ∧
      N.mem z ρ ∧ N.mem u L ∧ Diagram N U Ω A B Y j d ρ L l t ∧ N.atPair j R J ∧
      N.mem u J ∧ Column N B p b K D R ∧
      Encloses N U Ω ρ L ∧
      ∀ H, N.mem H A → ∀ C, N.mem C A → RegisterAt N A d H C → 
        Overlap N U δ H C j L ρ i ∧ RegistersInside N U ρ j C

theorem closedAligned_code (Ω δ A B z d u i p b K D : Nat) :
    Scope.codesIn (fun N U r => ClosedAligned N U (r Ω) (r δ) (r A) (r B) (r z) (r d) (r u) (r i) (r p) (r b) (r K) (r D)) := by
  exact Scope.changeCode (Scope.ciBex δ (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciBex (A+4) (Scope.ciBex (A+5) (Scope.ciBex (A+6) (Scope.ciBex 4 (Scope.ciAnd (Scope.ciMem (z+8) 7)
    (Scope.ciAnd (Scope.ciMem (u+8) 6)
    (Scope.ciAnd (diagram_code (Ω+8) (A+8) (B+8) 5 4 (d+8) 7 6 3 2)
    (Scope.ciAnd (Scope.ciEntry 4 1 0)
    (Scope.ciAnd (Scope.ciMem (u+8) 0)
    (Scope.ciAnd (column_code (B+8) (p+8) (b+8) (K+8) (D+8) 1)
    (Scope.ciAnd (encloses_code (Ω+8) 7 6)
    (Scope.ciBall (A+8) (Scope.ciBall (A+9) (Scope.ciImp (registerAt_code (A+10) (d+10) 1 0)
    (Scope.ciAnd (overlap_code (δ+10) 1 0 6 8 9 (i+10))
    (registersInside_code 9 6 0)))))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
