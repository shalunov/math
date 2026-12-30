import IU13BMountNearDuoSheetReaderCarries
import IU13BMountNearDuoSheetReaderDispatch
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

def Gives (N : ZFCModel.{0}) (U Zero Ω δ Rank Sats Lang Pay Dom Ar Types p n k z₀ z₁ K c b Key : N.obj) :=
  ∀ w, N.mem w Types → ∀ τ, N.mem τ δ → ∀ u, N.mem u Types → ∀ d, N.mem d δ →
    N.atPair Dom w τ → N.atPair Ar w p → N.atPair Dom u d → N.atPair Ar u n →
    ∀ D, N.mem D U → ∀ s, N.mem s U → ∀ t, N.mem t U → N.atPair Pay w D →
    Carries N z₀ z₁ K c τ D → Scene N U Zero Ω δ Rank Sats Lang Pay w u p n k s t →
    ∀ z, N.mem z δ → N.mem τ z → RankInaccessibleAt N U z →
    ∀ A, N.mem A U → ∀ B, N.mem B U → WideRank N U z A → WideRank N U τ B →
    Dispatch N U Ω δ A B z τ u b z₀ Key D

theorem gives_code (Zero Ω δ Rank Sats Lang Pay Dom Ar Types p n k z₀ z₁ K c b Key : Nat) :
    Scope.codesIn (fun N U r => Gives N U (r Zero) (r Ω) (r δ) (r Rank) (r Sats) (r Lang) (r Pay) (r Dom) (r Ar) (r Types) (r p) (r n) (r k) (r z₀) (r z₁) (r K) (r c) (r b) (r Key)) := by
  exact Scope.changeCode (Scope.ciBall Types (Scope.ciBall (δ+1) (Scope.ciBall (Types+2) (Scope.ciBall (δ+3) (Scope.ciImp (Scope.ciEntry (Dom+4) 3 2)
    (Scope.ciImp (Scope.ciEntry (Ar+4) 3 (p+4))
    (Scope.ciImp (Scope.ciEntry (Dom+4) 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+4) 1 (n+4))
    (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Pay+7) 6 2)
    (Scope.ciImp (carries_code (z₀+7) (z₁+7) (K+7) (c+7) 5 2)
    (Scope.ciImp (scene_code (Zero+7) (Ω+7) (δ+7) (Rank+7) (Sats+7) (Lang+7) (Pay+7) 6 4 (p+7) (n+7) (k+7) 1 0)
    (Scope.ciBall (δ+7) (Scope.ciImp (Scope.ciMem 6 0)
    (Scope.ciImp (native_rank_inaccessible_code 0)
    (Scope.ciAll (Scope.ciAll (Scope.ciImp (wide_code 2 1)
    (Scope.ciImp (wide_code 8 0)
    (dispatch_code (Ω+10) (δ+10) 1 0 2 8 7 (b+10) (z₀+10) (Key+10) 5)))))))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
