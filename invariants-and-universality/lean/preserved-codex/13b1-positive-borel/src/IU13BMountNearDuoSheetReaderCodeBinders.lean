import IU13BMountNearDuoSheetReaderCodeWith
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
def popVar {X : Type} : Nat ⊕ X → Nat ⊕ X
  | .inl k => .inl k.pred
  | .inr x => .inr x

def slotVar {X : Type} (a : Nat → Nat ⊕ X) (i : Nat) :=
  match a i with
  | .inl 0 => 0
  | _ => i+1

theorem CodeWith.every {P : (Nat → M.obj) → M.obj → Prop}
    (p : CodeWith M (fun s => P (fun i => s (i+1)) (s 0))) :
    CodeWith M (fun s => ∀ x, P s x) := by
  obtain ⟨φ,a,h⟩ := p
  refine ⟨.all (rename (slotVar a) φ),popVar ∘ a,?_⟩
  intro s
  apply forall_congr'
  intro x
  have e : push x (evalEnv (popVar ∘ a) s) ∘ slotVar a = evalEnv a (push x s) := by
    funext i
    simp only [Function.comp_apply,slotVar,evalEnv]
    rcases eq : a i with (_|n)|z <;> simp [push,evalEnv,eq,popVar]
  exact (renamed M.mem _ _ φ).trans (by rw [e]; exact h (push x s))

theorem CodeWith.some {P : (Nat → M.obj) → M.obj → Prop}
    (p : CodeWith M (fun s => P (fun i => s (i+1)) (s 0))) :
    CodeWith M (fun s => ∃ x, P s x) :=
  (CodeWith.every (P := fun s x => ¬P s x) p.neg).neg.congr fun _ =>
    ⟨fun h => Classical.byContradiction fun n => h fun x a => n ⟨x,a⟩,
      fun ⟨x,h⟩ k => k x h⟩

variable {p' q' : (Nat → M.obj) → Prop}
theorem CodeWith.either (p : CodeWith M p') (q : CodeWith M q') :
    CodeWith M (fun s => p' s ∨ q' s) :=
  (p.neg.imp q).congr fun s =>
    ⟨fun h => (Classical.em (p' s)).elim Or.inl (fun n => .inr (h n)),fun h n => h.elim (fun a => (n a).elim) id⟩

theorem CodeWith.iff (p : CodeWith M p') (q : CodeWith M q') :
    CodeWith M (fun s => p' s ↔ q' s) :=
  ((p.imp q).both (q.imp p)).congr fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

