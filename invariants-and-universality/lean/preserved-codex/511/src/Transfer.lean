import Presentation
import Diagonal
import Multiplicity
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language Filter
open scoped FirstOrder

namespace IU.Ch5

variable {L : Language.{0,0}} {B M N I : Type}

/-- A finite approximation is one existential sentence. -/
theorem transfer_tests [L.Structure N] [L.Structure M] (he : N ≅[L] M)
    {α K : Type} [Finite α] [Finite K] (P : K → L.Formula α) (x : α → N) :
    ∃ y : α → M, ∀ k, (P k).Realize x ↔ (P k).Realize y := by
  classical
  let Q (k : K) := if (P k).Realize x then P k else (P k).not
  let S : L.Sentence := ((Formula.iInf Q).relabel (Sum.inr : α → Empty ⊕ α)).iExs α
  have sat (X : Type) [L.Structure X] : X ⊨ S ↔ ∃ z : α → X, ∀ k, (Q k).Realize z := by
    simp only [Sentence.Realize, S, Formula.realize_iExs, Formula.realize_relabel,
      Formula.realize_iInf, Sum.elim_comp_inr]
  have hn : N ⊨ S := by
    refine (sat N).mpr ⟨x,fun k => ?_⟩
    by_cases hk : (P k).Realize x <;> simp [Q,hk]
  obtain ⟨y,hy⟩ := (sat M).mp ((he.realize_sentence S).mp hn)
  refine ⟨y,fun k => ?_⟩
  by_cases hk : (P k).Realize x <;> simpa [Q,hk] using hy k

def relation [L.Structure M] (e : L.Formula Bool) (x y : M) :=
  e.Realize (fun b => if b then y else x)

def Admits [L.Structure M] (T : L.Theory) (e : L.Formula Bool) (a : M) :=
  ∃ N : T.ModelType, ∃ w : ℕ → N,
    (∀ n, ∀ φ : L.Formula Unit,
      (∀ x y : M, relation e x y → (φ.Realize (fun _ => x) ↔ φ.Realize (fun _ => y))) →
      (φ.Realize (fun _ => w n) ↔ φ.Realize (fun _ => a))) ∧
    ∀ n m, relation e (w n) (w m) → n = m

theorem up_model [L.Structure B] [Nonempty B] (T : L.Theory) [B ⊨ T] : Up B ⊨ T := by
  apply T.model_iff.mpr
  intro φ hφ
  exact (Ultraproduct.sentence_realize (M := fun _ => B) (u := hyperfilter ℕ) φ).mpr
    (Eventually.of_forall fun _ => T.realize_sentence_of_mem hφ)

variable [Countable L.Symbols] [L.Structure M] [Nonempty M]
variable {e : L.Formula Bool} {r : I → M}

/-- Different marked types may use entirely different models for their
infinite multiplicity hypotheses. Only the finite tests are transferred. -/
theorem Chosen.many_of_admits (C : Chosen L (relation e) r) {T : L.Theory}
    [M ⊨ T] (complete : T.IsComplete) (i : I) (h : Admits T e (r i)) :
    Many C.theory i := by
  classical
  obtain ⟨N,w,hw,hd⟩ := h
  refine ⟨r i,C.mark_iff.mpr (fun _ _ _ => Iff.rfl),?_⟩
  intro s m
  have formulas (q : ↥s) : ∃ φ : L.Formula Unit, q.val.val = Set.ofPred (φ.Realize (M := M)) :=
    Set.empty_definable_iff.mp q.val.property
  choose φ hφ using formulas
  let K := (Fin m × ↥s) ⊕ (Fin m × Fin m)
  let P : K → L.Formula (Fin m) := Sum.elim
    (fun p => (φ p.2).relabel (fun _ => p.1))
    (fun p => e.relabel (fun b => if b then p.2 else p.1))
  obtain ⟨y,hy⟩ := transfer_tests (complete.models_elementarily_equivalent N M) P
    (fun j => w j.val)
  let z (n : ℕ) := if hn : n < m then y ⟨n,hn⟩ else r i
  have coord (n : ℕ) (hn : n < m) : z n = y ⟨n,hn⟩ := dite_eq_left hn
  refine ⟨z,?_,?_⟩
  · intro n hn q hq hvar
    let k : ↥s := ⟨q,hq⟩
    have eq : q.val = Set.ofPred ((φ k).Realize (M := M)) := hφ k
    rw [eq] at hvar ⊢
    rw [coord n hn]
    have htest := hy (.inl (⟨n,hn⟩,k))
    simp only [P, Sum.elim_inl, Formula.realize_relabel, Function.comp_def] at htest
    exact htest.symm.trans (hw n (φ k) hvar)
  · intro n hn k hk hE
    rw [coord n hn,coord k hk] at hE
    have htest := hy (.inr (⟨n,hn⟩,⟨k,hk⟩))
    simp only [P, Sum.elim_inr, Formula.realize_relabel, Function.comp_def,
      apply_ite] at htest
    exact hd n k (htest.mpr hE)

end IU.Ch5

#print axioms IU.Ch5.Chosen.many_of_admits
