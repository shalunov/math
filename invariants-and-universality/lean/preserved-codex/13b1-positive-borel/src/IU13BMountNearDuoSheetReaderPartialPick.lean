import IU13BMountNearDuoSheetReaderLargeDesk
import IU13BMountNearDuoSheetReaderPairCode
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
theorem choose_partial {P : M.obj → M.obj → Prop} (A : M.obj)
    (code : ∀ i j : Nat, CodeWith M (fun q => P (q i) (q j))) :
    ∃ Y G, M.Map G A Y ∧ ∀ n, M.mem n A → (∃ x, P n x) → P n (M.app G n) := by
  apply choose_internal (P := fun n x => (∃ y, P n y) → P n x)
  · apply CodeWith.imp
    · apply CodeWith.some
      exact code 2 0
    exact code 1 0
  intro n _
  by_cases h : ∃ y, P n y
  · obtain ⟨a,v⟩ := h
    exact ⟨a,fun _ => v⟩
  exact ⟨M.empty,fun z => (h z).elim⟩

theorem local_pair (loc : Local M P) (x y : M.obj) (xp : M.mem x P) (yp : M.mem y P) :
    M.mem (M.ordered x y) P := by
  exact loc.toFiniteCore.ordered xp yp

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
