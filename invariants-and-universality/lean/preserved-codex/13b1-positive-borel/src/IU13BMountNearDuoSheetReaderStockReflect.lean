import IU13BMountNearDuoSheetReaderDownTables
import IU13BMountNearDuoSheetReaderActualNarrow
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
variable {κ Q : M.obj}
variable (fold : Counted M X A B f)
variable (pa : M.mem P A) (ka : M.mem κ A) (ra : M.mem ρ A) (ea : M.mem E A)
variable (fa : M.mem F A) (ha : M.mem H A) (ba : M.mem K A) (la : M.mem l A) (ta : M.mem t A)

def UnderRank (M : ZFCModel.{0}) (A P x : M.obj) := M.mem x A ∧ M.mem x P
theorem cons_rank {v : Nat → M.obj} (hx : UnderRank M A P x)
    (ok : ∀ i, UnderRank M A P (v i)) : ∀ i, UnderRank M A P (push x v i) := by
  rintro (_|i)
  · exact hx
  exact ok i

include fold pa in
theorem Counted.clause (tp : M.isTrans P)
    {test : (N : ZFCModel.{0}) → N.obj → (Nat → N.obj) → Prop} (code : Scope.codesIn test)
    (n : Nat) (row : Nat → M.obj) (hc : UnderRank M A P c)
    (valid : ∀ i, UnderRank M A P (row i)) :
    test M (M.app f P) (Loom.paramValue M n (fun i => M.app f (row i)) (M.app f c)) ↔
    test M P (Loom.paramValue M n row c) := by
  obtain ⟨j,el,up,_⟩ := fold.inverse pa
  have t := transport_local code el (fold.section_trans pa tp) tp n
    (fun i => M.app f (row i)) ((fold.mem hc.1 pa).mpr hc.2)
    (fun i _ => (fold.mem (valid i).1 pa).mpr (valid i).2)
  have eq : (fun i => M.app j (M.app f (row i))) = row :=
    funext fun i => up _ (valid i).1 (valid i).2
  rw [eq,up _ hc.1 hc.2] at t
  exact t

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


