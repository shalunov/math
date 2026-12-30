import IU13BMountNearDuoSheetReaderTermAt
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
variable {a' b' : (Nat → M.obj) → M.obj}
theorem term_empty (M : ZFCModel.{0}) : TermAt M (fun _ => M.empty) := by
  intro _ j
  have expr : M.D (fun s => ∀ z, ¬M.mem z (s j)) := by sets16410
  apply expr.congr
  intro s
  exact ⟨fun h => M.laws.ext _ _ (fun z => iff_of_false (h _) (M.laws.empty_spec z)),
    fun e z => by rw [e]; exact M.laws.empty_spec z⟩

theorem TermAt.pair (a : TermAt M a') (b : TermAt M b') :
    TermAt M (fun s => M.pair (a' s) (b' s)) := a.binary b M.pair (D.pairEq M)

theorem TermAt.ordered (a : TermAt M a') (b : TermAt M b') :
    TermAt M (fun s => M.ordered (a' s) (b' s)) := (a.pair a).pair (a.pair b)

theorem TermAt.succ (a : TermAt M a') :
    TermAt M (fun s => M.succ (a' s)) := a.unary M.succ (D.succEq M)

theorem TermAt.union (a : TermAt M a') :
    TermAt M (fun s => M.sUnion (a' s)) := by
  apply a.unary M.sUnion
  intro i j
  have expr : M.D (fun s => ∀ z, M.mem z (s i) ↔ ∃ y, M.mem y (s j) ∧ M.mem z y) := by sets16410
  apply expr.congr
  intro s
  exact ⟨fun h => M.laws.ext _ _ (fun z => (h z).trans (M.laws.union_spec _ _).symm),
    fun e z => by rw [e];exact M.laws.union_spec _ _⟩

theorem TermAt.power (a : TermAt M a') :
    TermAt M (fun s => M.power (a' s)) := by
  apply a.unary M.power
  intro i j
  have expr : M.D (fun s => ∀ z, M.mem z (s i) ↔ M.sub z (s j)) := by sets16410
  apply expr.congr
  intro s
  exact ⟨fun h => M.laws.ext _ _ (fun z => (h z).trans (M.laws.power_spec _ _).symm),
    fun e z => by rw [e];exact M.laws.power_spec _ _⟩

theorem TermAt.app (ok : DefaultEmpty M) (a : TermAt M a') (b : TermAt M b') :
    TermAt M (fun s => M.app (a' s) (b' s)) := by
  apply a.binary b M.app
  intro i j k
  have expr : M.D (fun s => (M.atPair (s j) (s k) (s i) ∧ ∀ z, M.atPair (s j) (s k) z → z = s i) ∨
      (s i = M.empty ∧ ¬∃ b, M.atPair (s j) (s k) b ∧ ∀ z, M.atPair (s j) (s k) z → z = b)) := by
    apply D.either
    · sets16410
    apply D.both
    · exact (term_var M i).eq (term_empty M)
    sets16410
  exact expr.congr fun _ => (ok.graph _ _ _).symm
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

