import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice

/-! Independent-Classes.tex, ind:thm:class, lines 105–108. -/

namespace IU.Ch5

open Set

/-- Close a countable set under chosen witnesses to all first-order formulas.
Here `D α` consists of the relations defined on tuples of shape `α`. The
witness takes the `none` slot, while the parameters take the `some` slots. -/
theorem countable_hull {M : Type} (D : ∀ α : Type, Set ((α → M) → Prop))
    (hc : ∀ n : ℕ, (D (Option (Fin n))).Countable)
    (hp : ∀ {α β : Type} [Finite α] [Finite β] {P : (α → M) → Prop},
      P ∈ D α → ∀ f : α → β, (fun x : β → M => P (x ∘ f)) ∈ D β)
    (S : Set M) (hS : S.Countable) :
    ∃ B : Set M, B.Countable ∧ S ⊆ B ∧
      (∀ (α : Type) [Finite α] (P : (Option α → M) → Prop), P ∈ D (Option α) →
        ∀ x : α → M, (∀ a, x a ∈ B) →
          (∃ y, P (fun o => Option.elim o y x)) →
            ∃ y ∈ B, P (fun o => Option.elim o y x)) := by
  classical
  let step (A : Set M) : Set M := A ∪
    ⋃ (n : ℕ) (P : D (Option (Fin n))) (x : Fin n → A)
      (h : ∃ y, P.val (fun o => Option.elim o y (fun i => (x i).val))), {h.choose}
  have small (A : Set M) (hA : A.Countable) : (step A).Countable := by
    have := hA.to_subtype
    refine hA.union (countable_iUnion fun n => ?_)
    have := (hc n).to_subtype
    exact countable_iUnion fun _ => countable_iUnion fun _ =>
      countable_iUnion fun _ => countable_singleton _
  let stage : ℕ → Set M := Nat.rec S fun _ A => step A
  have mono : Monotone stage := monotone_nat_of_le_succ fun _ => subset_union_left
  have hs (i : ℕ) : (stage i).Countable := by
    induction i with
    | zero => exact hS
    | succ i ih => exact small (stage i) ih
  refine ⟨⋃ i, stage i, countable_iUnion hs, subset_iUnion stage 0, ?_⟩
  intro α _ P hP x hx h
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun a => mem_iUnion.mp (hx a))
  obtain ⟨k, hk⟩ := (finite_range f).bddAbove
  have hxk (a : α) : x a ∈ stage k := mono (hk (mem_range_self a)) (hf a)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let Q : D (Option (Fin n)) := ⟨_, hp hP (Option.map e)⟩
  let z : Fin n → stage k := fun i => ⟨_, hxk (e.symm i)⟩
  have eq (y : M) : Q.val (fun o => Option.elim o y (fun i => (z i).val)) =
      P (fun o => Option.elim o y x) := by
    change P ((fun o => Option.elim o y (fun i => (z i).val)) ∘ Option.map e) = _
    apply congrArg P
    funext o
    cases o <;> simp [z]
  have hQ : ∃ y, Q.val (fun o => Option.elim o y (fun i => (z i).val)) :=
    h.imp fun y hy => (eq y).symm ▸ hy
  refine ⟨hQ.choose, mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩, (eq _).mp hQ.choose_spec⟩
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Q, mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hQ, rfl⟩⟩⟩⟩

end IU.Ch5

#print axioms IU.Ch5.countable_hull
