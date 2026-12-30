import IU13BMountNearDuoSheetReaderCodeBinders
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
variable {p' : (Nat → M.obj) → Prop}

theorem CodeWith.capture (p : CodeWith M p') (s : Nat → M.obj) :
    ∃ φ : Formula, ∃ a : Nat → M.obj, ∀ x, φ.holds M.mem (push x a) ↔ p' (push x s) := by
  obtain ⟨φ,v,h⟩ := p
  refine ⟨rename (slotVar v) φ,evalEnv (popVar ∘ v) s,?_⟩
  intro x
  have e : push x (evalEnv (popVar ∘ v) s) ∘ slotVar v = evalEnv v (push x s) := by
    funext i
    simp only [Function.comp_apply,slotVar,evalEnv]
    rcases eq : v i with (_|n)|z <;> simp [push,evalEnv,eq,popVar]
  exact (renamed M.mem _ _ φ).trans (by rw [e]; exact h (push x s))

theorem CodeWith.cut (p : CodeWith M p') (s : Nat → M.obj) (A : M.obj) :
    ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ p' (push x s) := by
  obtain ⟨φ,v,h⟩ := p.capture s
  obtain ⟨B,b⟩ := M.laws.separation φ v A
  exact ⟨B,fun x => (b _).trans (and_congr_right (fun _ => h x))⟩

theorem CodeWith.induct (p : CodeWith M p') (s : Nat → M.obj)
    (start : p' (push M.empty s))
    (step : ∀ i, M.mem i M.omega → p' (push i s) → p' (push (M.succ i) s)) :
    ∀ i, M.mem i M.omega → p' (push i s) := by
  obtain ⟨A,test⟩ := p.cut s M.omega
  have h : M.inductiveSet A :=
    ⟨(test _).mpr ⟨M.laws.infinity.1.1,start⟩,fun i ia =>
      (test _).mpr ⟨M.laws.infinity.1.2 _ ((test _).mp ia).1,step i ((test _).mp ia).1 ((test _).mp ia).2⟩⟩
  exact fun i iw => ((test _).mp (M.laws.infinity.2 _ h _ iw)).2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

