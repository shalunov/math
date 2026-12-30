import IU13BMountNearDuoSheetReaderSquares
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

def Shelters (N : ZFCModel.{0}) (U β C : N.obj) :=
  N.isTrans C ∧ N.sub β C ∧ Squares N C ∧
    (∀ D, N.mem D C → ∀ x, N.mem x U → N.sub x D → N.mem x C) ∧
    ∀ D, N.mem D C → ∃ I, N.mem I C ∧ ∀ x, N.mem x U → (N.mem x I ↔ N.sub x D)

theorem shelters_code (β C : Nat) :
    Scope.codesIn (fun N U r => Shelters N U (r β) (r C)) := by
  exact Scope.changeCode (Scope.ciAnd (trans_code C)
    (Scope.ciAnd (Scope.ciSub β C)
    (Scope.ciAnd (squares_code C)
    (Scope.ciAnd (Scope.ciBall C (Scope.ciAll (Scope.ciImp (Scope.ciSub 0 1)
    (Scope.ciMem 0 (C+2)))))
    (Scope.ciBall C (Scope.ciBex (C+1) (Scope.ciAll (Scope.ciIff (Scope.ciMem 0 1)
    (Scope.ciSub 0 2))))))))) (fun _ _ _ => Iff.rfl)

def Sheltered (N : ZFCModel.{0}) (U δ : N.obj) :=
  ∀ β, N.mem β δ → RankInaccessibleAt N U β → ∀ C, N.mem C U → WideRank N U β C →
    Shelters N U β C

theorem sheltered_code (δ : Nat) :
    Scope.codesIn (fun N U r => Sheltered N U (r δ)) := by
  exact Scope.changeCode (Scope.ciBall δ (Scope.ciImp (native_rank_inaccessible_code 0)
    (Scope.ciAll (Scope.ciImp (wide_code 1 0)
    (shelters_code 1 0))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
