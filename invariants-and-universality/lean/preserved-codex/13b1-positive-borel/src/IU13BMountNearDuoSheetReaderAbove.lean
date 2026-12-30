import IU13BMountNearDuoSheetReaderRise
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

def Above (N : ZFCModel.{0}) (U δ W d B : N.obj) :=
  ∀ i, N.mem i δ → N.mem d i → ∃ V, N.mem V U ∧ Val N W i V ∧ N.sub B V

theorem above_code (δ W d B : Nat) :
    Scope.codesIn (fun N U r => Above N U (r δ) (r W) (r d) (r B)) := by
  exact Scope.changeCode (Scope.ciBall δ (Scope.ciImp (Scope.ciMem (d+1) 0)
    (Scope.ciSome (Scope.ciAnd (val_code (W+2) 1 0)
    (Scope.ciSub (B+2) 0))))) (fun _ _ _ => Iff.rfl)

theorem lift_above {δ W d B : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem δ X) (h1 : M.mem W X) (h2 : M.mem d X) (h3 : M.mem B X)
    (law : Above M X δ W d B) :
    Above M P (M.app f δ) (M.app f W) (M.app f d) (M.app f B) := by
  let row : Nat → M.obj := push δ (push W (push d (fun _ => B)))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (fun _ => h3)))
  exact (transport_local (above_code 0 1 2 3) el tx tp 3 row h3 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
