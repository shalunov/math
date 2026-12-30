import IU13BMountNearDuoSheetReaderForwarded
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}
variable {π : M.obj}
def RankChoice (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ U n q : M.obj) :=
  ∃ A B : Snapshot M, A.At U n ∧ B.At U (M.succ n) ∧
    ∃ P F H g v ξ flag want π, q = M.ordered g π ∧
      Circuit p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ A B P F H g v ξ flag want ∧
      Supported M δ A.X P B.X g A.i ξ ∧
      Forwarded p₀ Z A.X A.f A.h A.i A.models A.labels A.charts A.turn P F H π

theorem code_rank_choice (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ U : M.obj) (n q : Nat) :
    CodeWith M (fun s => RankChoice p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U (s n) (s q)) := by
  unfold RankChoice
  apply coded_two
  iterate 32 apply CodeWith.some
  iterate 2
    apply CodeWith.both
    · simp only [Snapshot.At,Snapshot.key,probe,Loom.packet]
      playcode ok
  iterate 9 apply CodeWith.some
  apply CodeWith.both
  · playcode ok
  apply CodeWith.both
  · apply code_circuit ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀
  apply CodeWith.both
  · apply code_supported ok a₁.inc.1.1
  apply code_forwarded ok p₀ Z

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


