import IU13BMountNearDuoSheetReaderRankTerms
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

def evalEnv {X : Type} (a : Nat → Nat ⊕ X) (s : Nat → X) (n : Nat) :=
  (a n).elim s id

def CodeWith (M : ZFCModel.{0}) (P : (Nat → M.obj) → Prop) :=
  ∃ φ : Formula, ∃ a : Nat → Nat ⊕ M.obj, ∀ s, φ.holds M.mem (evalEnv a s) ↔ P s

def interlace {X : Type} (a b : Nat → X) (n : Nat) :=
  if n % 2 = 0 then a (n/2) else b (n/2)

theorem interlace_left {X : Type} (a b : Nat → X) (n : Nat) :
    interlace a b (2*n) = a n := by
  unfold interlace
  rw [ite_eq_left (by omega),show 2*n/2 = n by omega]

theorem interlace_right {X : Type} (a b : Nat → X) (n : Nat) :
    interlace a b (2*n+1) = b n := by
  unfold interlace
  rw [ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

variable {p' q' : (Nat → M.obj) → Prop}
theorem from_formula (a : M.D p') : CodeWith M p' := by
  obtain ⟨φ,h⟩ := a
  exact ⟨φ,Sum.inl,h⟩

theorem CodeWith.imp (p : CodeWith M p') (q : CodeWith M q') :
    CodeWith M (fun s => p' s → q' s) := by
  obtain ⟨φ,a,ha⟩ := p
  obtain ⟨ψ,b,hb⟩ := q
  refine ⟨.imp (rename (fun n => 2*n) φ) (rename (fun n => 2*n+1) ψ),interlace a b,?_⟩
  intro s
  have l : evalEnv (interlace a b) s ∘ (fun n => 2*n) = evalEnv a s := by
    funext i
    simp only [Function.comp_apply,evalEnv,interlace_left]
  have r : evalEnv (interlace a b) s ∘ (fun n => 2*n+1) = evalEnv b s := by
    funext i
    simp only [Function.comp_apply,evalEnv,interlace_right]
  rw [Formula.holds,renamed,renamed,l,r,ha,hb]

theorem CodeWith.congr (p : CodeWith M p') (h : ∀ s, p' s ↔ q' s) : CodeWith M q' := by
  obtain ⟨φ,a,ha⟩ := p
  exact ⟨φ,a,fun s => (ha s).trans (h s)⟩

theorem CodeWith.neg (p : CodeWith M p') : CodeWith M (fun s => ¬p' s) :=
  p.imp (q' := fun _ => False) (from_formula ⟨.bot,fun _ => Iff.rfl⟩)

theorem CodeWith.both (p : CodeWith M p') (q : CodeWith M q') :
    CodeWith M (fun s => p' s ∧ q' s) :=
  (p.imp q.neg).neg.congr fun _ => ⟨fun h => ⟨Classical.byContradiction (fun n => h fun a _ => n a),
    Classical.byContradiction (fun n => h fun _ b => n b)⟩,fun h k => k h.1 h.2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
