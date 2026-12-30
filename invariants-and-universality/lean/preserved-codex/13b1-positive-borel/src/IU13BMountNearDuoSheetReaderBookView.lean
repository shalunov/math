import IU13BMountNearDuoSheetReaderSliceEntry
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

def BookView (N : ZFCModel.{0}) (U Ω X Y j ρ K : N.obj) :=
  (∀ n, N.mem n Ω → ∀ S, N.mem S X → ∃ q, N.mem q U ∧ q = N.ordered n S ∧
      ∃ B, N.mem B U ∧ N.atPair K q B) ∧
    ∀ n, N.mem n Ω → ∀ S, N.mem S U → ∀ q, N.mem q U → q = N.ordered n S →
      ∀ B, N.mem B U → N.atPair K q B → N.mem S X ∧
        ∀ C, N.mem C Y → N.atPair j S C → ∀ t, N.mem t U →
          (N.mem t B ↔ N.Map t n ρ ∧ N.mem t C)

theorem bookView_code (Ω X Y j ρ K : Nat) :
    Scope.codesIn (fun N U r => BookView N U (r Ω) (r X) (r Y) (r j) (r ρ) (r K)) := by
  exact Scope.changeCode (Scope.ciAnd (Scope.ciBall Ω (Scope.ciBall (X+1) (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 0 2 1)
    (Scope.ciSome (Scope.ciEntry (K+4) 1 0))))))
    (Scope.ciBall Ω (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciOrdered 0 2 1)
    (Scope.ciAll (Scope.ciImp (Scope.ciEntry (K+4) 1 0)
    (Scope.ciAnd (Scope.ciMem 2 (X+4))
    (Scope.ciBall (Y+4) (Scope.ciImp (Scope.ciEntry (j+5) 3 0)
    (Scope.ciAll (Scope.ciIff (Scope.ciMem 0 2)
    (Scope.ciAnd (Scope.ciMap 0 5 (ρ+6))
    (Scope.ciMem 0 1)))))))))))))) (fun _ _ _ => Iff.rfl)

def LayerViews (N : ZFCModel.{0}) (U Ω R : N.obj) :=
  ∀ X, N.mem X R → ∀ Y, N.mem Y U → ∀ j, N.mem j U → N.Map j X Y →
    ∀ ρ, N.mem ρ R → ∃ K, N.mem K R ∧ BookView N U Ω X Y j ρ K

theorem layerViews_code (Ω R : Nat) :
    Scope.codesIn (fun N U r => LayerViews N U (r Ω) (r R)) := by
  exact Scope.changeCode (Scope.ciBall R (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciMap 0 2 1)
    (Scope.ciBall (R+3) (Scope.ciBex (R+4) (bookView_code (Ω+5) 4 3 2 1 0))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
