import IU13BMountNearDuoSheetReaderPower
import IU13BMountNearDuoSheetReaderPrecise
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

def Licensed (N : ZFCModel.{0}) (U Zero One Ω δ Rank Sats Lang Pay Dom Ar Accept Var Stamp PowerP Child Masks EncName namedδ : N.obj) :=
  ∀ u, N.mem u Accept → ∀ d, N.mem d δ → ∀ q, N.mem q Ω → ∀ j, N.mem j Ω →
    j = N.succ q → N.atPair Dom u d → N.atPair Ar u j →
    ∀ β, N.mem β U → ∀ η, N.mem η U → ∀ g, N.mem g U → ∀ Ht, N.mem Ht U →
    η = N.succ β → N.mem δ β → Tested N U Ω Rank Sats Lang Pay u η g Ht →
      PowerAt N Ht Ω Zero One Zero Var Stamp q d PowerP Child Masks EncName namedδ δ g

theorem licensed_code (Zero One Ω δ Rank Sats Lang Pay Dom Ar Accept Var Stamp PowerP Child Masks EncName namedδ : Nat) :
    Scope.codesIn (fun N U r => Licensed N U (r Zero) (r One) (r Ω) (r δ) (r Rank) (r Sats) (r Lang) (r Pay) (r Dom) (r Ar) (r Accept) (r Var) (r Stamp) (r PowerP) (r Child) (r Masks) (r EncName) (r namedδ)) := by
  exact Scope.changeCode (Scope.ciBall Accept (Scope.ciBall (δ+1) (Scope.ciBall (Ω+2) (Scope.ciBall (Ω+3) (Scope.ciImp (next_code 1 0)
    (Scope.ciImp (Scope.ciEntry (Dom+4) 3 2)
    (Scope.ciImp (Scope.ciEntry (Ar+4) 3 0)
    (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciImp (next_code 3 2)
    (Scope.ciImp (Scope.ciMem (δ+8) 3)
    (Scope.ciImp (tested_code (Ω+8) (Rank+8) (Sats+8) (Lang+8) (Pay+8) 7 2 1 0)
    (powerAt_code 0 (Ω+8) (Zero+8) (One+8) (Zero+8) (Var+8) (Stamp+8) 5 6 (PowerP+8) (Child+8) (Masks+8) (EncName+8) (namedδ+8) (δ+8) 1))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
