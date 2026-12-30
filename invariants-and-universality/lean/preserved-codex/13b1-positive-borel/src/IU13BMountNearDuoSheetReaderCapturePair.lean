import IU13BMountNearDuoSheetReaderRecordedOpening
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
open IU11121.Extension

def pairSlot {X : Type} (a : Nat → Nat ⊕ X) (i : Nat) :=
  match a i with
  | .inl 0 => 0
  | .inl 1 => 1
  | _ => i+2

theorem CodeWith.capture₂ {p' : (Nat → M.obj) → Prop} (p : CodeWith M p') (s : Nat → M.obj) :
    ∃ φ : Formula, ∃ a : Nat → M.obj, ∀ x y,
      φ.holds M.mem (push y (push x a)) ↔ p' (push y (push x s)) := by
  obtain ⟨φ,v,h⟩ := p
  refine ⟨rename (pairSlot v) φ,evalEnv (popVar ∘ popVar ∘ v) s,?_⟩
  intro x y
  have e : push y (push x (evalEnv (popVar ∘ popVar ∘ v) s)) ∘ pairSlot v =
      evalEnv v (push y (push x s)) := by
    funext i
    simp only [Function.comp_apply,pairSlot,evalEnv]
    rcases eq : v i with (_|_|n)|z <;> simp [push,evalEnv,eq,popVar]
  exact (renamed M.mem _ _ φ).trans (by rw [e]; exact h (push y (push x s)))

theorem finite_environment (M : ZFCModel.{0}) (s : Nat → M.obj) (T : M.obj) (n : Nat) :
    ∃ A, M.sub T A ∧ ∀ i, i < n → M.mem (s i) A := by
  induction n with
  | zero => exact ⟨T,fun _ h => h,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨A,q,h⟩ := ih
    refine ⟨M.adjoin A (s n),fun _ u => (M.adjoin_iff _ _ _).mpr (.inl (q _ u)),?_⟩
    intro i a
    apply (M.adjoin_iff _ _ _).mpr
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with l|rfl
    · exact .inl (h _ l)
    exact .inr rfl
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

