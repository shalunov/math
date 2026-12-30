import IU13BMountNearDuoSheetReaderRegister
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

def Overlap (N : ZFCModel.{0}) (U δ H C j L ρ d : N.obj) :=
  ∃ β, N.mem β δ ∧ N.mem d β ∧ N.mem β ρ ∧
    ∃ A, N.mem A U ∧ ∃ B, N.mem B U ∧
    WideRank N U β A ∧ WideRank N U d B ∧
    ∃ p, N.mem p L ∧ ∃ q, N.mem q L ∧ p = N.ordered β A ∧ q = N.ordered d B ∧
    ∃ G, N.mem G U ∧ ∃ I, N.mem I U ∧
    N.atPair j H G ∧ N.atPair j C I ∧ N.mem β I ∧ N.mem p G ∧ N.mem q G

theorem overlap_code (δ H C j L ρ d : Nat) :
    Scope.codesIn (fun N U r => Overlap N U (r δ) (r H) (r C) (r j) (r L) (r ρ) (r d)) := by
  exact Scope.changeCode (Scope.ciBex δ (Scope.ciAnd (Scope.ciMem (d+1) 0)
    (Scope.ciAnd (Scope.ciMem 0 (ρ+1))
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (wide_code 2 1)
    (Scope.ciAnd (wide_code (d+3) 0)
    (Scope.ciBex (L+3) (Scope.ciBex (L+4) (Scope.ciAnd (Scope.ciOrdered 1 4 3)
    (Scope.ciAnd (Scope.ciOrdered 0 (d+5) 2)
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (j+7) (H+7) 1)
    (Scope.ciAnd (Scope.ciEntry (j+7) (C+7) 0)
    (Scope.ciAnd (Scope.ciMem 6 0)
    (Scope.ciAnd (Scope.ciMem 3 1)
    (Scope.ciMem 2 1)))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
