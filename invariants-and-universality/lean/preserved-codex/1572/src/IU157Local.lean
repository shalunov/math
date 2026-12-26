module

public import IU157Existentials

/-! Expose the finite witness block in the companion's existential
equivalents, retaining the original finite set of free variables. -/

@[expose] public section
open FirstOrder FirstOrder.Language

universe u

namespace IU.Root.Ch17.JointGroups.Boundary.Olive

variable {L : Language.{u,u}} {T S : L.Theory} {α : Type}

/-- Strip the existential prefix and record the number of variables it bound. -/
private theorem matrix {n : ℕ} {p : L.BoundedFormula α n} (hp : p.IsExistential) :
    ∃ (k : ℕ) (q : L.BoundedFormula α k), q.IsQF ∧ p.exs = q.exs := by
  induction hp with
  | of_isQF h => exact ⟨_,_,h,rfl⟩
  | ex _ ih => exact ih

private theorem free_matrix {k : ℕ} {q : L.BoundedFormula α k} (hq : q.IsQF) :
    q.toFormula.IsQF := by
  induction hq with
  | falsum => exact .falsum
  | of_isAtomic ha =>
    cases ha with
    | equal => exact .of_isAtomic (.equal _ _)
    | rel => exact .of_isAtomic (.rel _ _)
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂

/-- Every formula in finitely many free variables has a single existential
quantifier-free presentation throughout the companion. -/
theorem uniform_cover [Finite α] (h : SemanticModelCompanion T S) (φ : L.Formula α) :
    ∃ (k : ℕ) (q : L.Formula (α ⊕ Fin k)), q.IsQF ∧
      ∀ (M : IUModel S) (x : α → M),
        φ.Realize x ↔ ∃ w : Fin k → M, q.Realize (Sum.elim x w) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨p,hp,he⟩ := h.existentialEquivalents n (φ.relabel e)
  obtain ⟨k,q,hq,hp'⟩ := matrix hp
  change p = q.exs at hp'
  let f : Fin n ⊕ Fin k → α ⊕ Fin k := Sum.map e.symm id
  refine ⟨k,q.toFormula.relabel f,(free_matrix hq).relabel (Sum.inl ∘ f),?_⟩
  intro M x
  have hφ := he M (x ∘ e.symm)
  rw [Formula.realize_relabel, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, hp', BoundedFormula.realize_exs] at hφ
  rw [hφ]
  apply exists_congr
  intro w
  rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
  rfl

#print axioms uniform_cover

end IU.Root.Ch17.JointGroups.Boundary.Olive
