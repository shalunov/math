import IU13BMountNearDuoSheetReaderIssuedAbove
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

def Encloses (N : ZFCModel.{0}) (U Ω ρ L : N.obj) :=
  RankInaccessibleAt N U ρ ∧ WideRank N U ρ L ∧
    ∀ g, N.mem g U → N.Map g Ω L → N.mem g L

theorem encloses_code (Ω ρ L : Nat) :
    Scope.codesIn (fun N U r => Encloses N U (r Ω) (r ρ) (r L)) := by
  exact Scope.changeCode (Scope.ciAnd (native_rank_inaccessible_code ρ)
    (Scope.ciAnd (wide_code ρ L)
    (Scope.ciAll (Scope.ciImp (Scope.ciMap 0 (Ω+1) (L+1))
    (Scope.ciMem 0 (L+1)))))) (fun _ _ _ => Iff.rfl)

def RegistersInside (N : ZFCModel.{0}) (U ρ j C : N.obj) :=
  ∀ S, N.mem S U → N.atPair j C S → ∀ β, N.mem β ρ → N.mem β S → RankInaccessibleAt N U β

theorem registersInside_code (ρ j C : Nat) :
    Scope.codesIn (fun N U r => RegistersInside N U (r ρ) (r j) (r C)) := by
  exact Scope.changeCode (Scope.ciAll (Scope.ciImp (Scope.ciEntry (j+1) (C+1) 0)
    (Scope.ciBall (ρ+1) (Scope.ciImp (Scope.ciMem 0 1)
    (native_rank_inaccessible_code 0))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
