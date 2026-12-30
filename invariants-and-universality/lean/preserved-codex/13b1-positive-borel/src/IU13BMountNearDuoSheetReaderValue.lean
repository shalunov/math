import IU13BMountNearDuoSheetRetained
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
def Val (N : ZFCModel.{0}) (G x y : N.obj) :=
  N.atPair G x y ∧ ∀ z, N.atPair G x z → z = y

theorem val_code (G x y : Nat) :
    Scope.codesIn (fun N _ r => Val N (r G) (r x) (r y)) := by
  refine Scope.ciChange (Scope.ciAnd (Scope.ciEntry G x y) (Scope.ciAll
    (Scope.ciImp (Scope.ciEntry (G+1) (x+1) 0) (Scope.ciEq 0 (y+1))))) ?_
  intro N U tr r mem
  exact ⟨fun h => ⟨h.1,fun _ p => h.2 _ (cell tr (mem G) p).2 p⟩,
    fun h => ⟨h.1,fun _ _ => h.2 _⟩⟩

theorem Val.read (h : Val M G x y) : M.app G x = y :=
  M.laws.application _ _ _ h.1 h.2

theorem val_pair (m : M.Map G A B) (e : M.atPair G x y) : Val M G x y :=
  ⟨e,fun _ p => (map_at m p).symm.trans (map_at m e)⟩

theorem val_at (m : M.Map G A B) (a : M.mem x A) : Val M G x (M.app G x) :=
  val_pair m (m.2 _ a).2

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
