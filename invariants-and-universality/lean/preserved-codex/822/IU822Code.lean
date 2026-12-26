import IU822ZF

namespace IU822Internal
open FirstOrder FirstOrder.Language SyntaxZF
universe u
variable {α : Type} {M : Type u} [L.Structure M]

/-- A syntactic formula and its realization in all assignments to the variables.
α enumerates the free variables, independently of internal numerals. -/
def Expressible (P : (α → M) → Prop) : Prop :=
  ∃ φ : L.Formula α, ∀ v : α → M, φ.Realize v ↔ P v

namespace Code
variable {P Q : (α → M) → Prop}
variable {R : (α ⊕ Unit → M) → Prop}

theorem dmem (x y : α) : Expressible (M := M) (fun v => mem (v x) (v y)) :=
  ⟨atom x y, fun v => atom_iff v x y⟩

theorem deq (x y : α) : Expressible (M := M) (fun v => v x = v y) :=
  ⟨same x y, fun v => same_iff v x y⟩

theorem dnot (p : Expressible P) : Expressible (fun v => ¬ P v) := by
  obtain ⟨f,h⟩ := p
  exact ⟨f.not, fun v => Formula.realize_not.trans (not_congr (h v))⟩

theorem dand (p : Expressible P) (q : Expressible Q) : Expressible (fun v => P v ∧ Q v) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := q
  exact ⟨f ⊓ g, fun v => Formula.realize_inf.trans (and_congr (h v) (k v))⟩

theorem dor (p : Expressible P) (q : Expressible Q) : Expressible (fun v => P v ∨ Q v) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := q
  exact ⟨f ⊔ g, fun v => Formula.realize_sup.trans (or_congr (h v) (k v))⟩

theorem dimp (p : Expressible P) (q : Expressible Q) : Expressible (fun v => P v → Q v) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := q
  exact ⟨f.imp g, fun v => Formula.realize_imp.trans (imp_congr (h v) (k v))⟩

theorem diff (p : Expressible P) (q : Expressible Q) : Expressible (fun v => P v ↔ Q v) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := q
  exact ⟨f.iff g, fun v => Formula.realize_iff.trans (iff_congr (h v) (k v))⟩

theorem dall (p : Expressible R) :
    Expressible (fun v => ∀ x, R (Sum.elim v (fun _ => x))) := by
  obtain ⟨f,h⟩ := p
  exact ⟨every f, fun v => (every_iff v f).trans (forall_congr' fun _ => h _)⟩

theorem dex (p : Expressible R) :
    Expressible (fun v => ∃ x, R (Sum.elim v (fun _ => x))) := by
  obtain ⟨f,h⟩ := p
  exact ⟨someOne f, fun v => (someOne_iff v f).trans (exists_congr fun _ => h _)⟩

theorem duniq (p : Expressible R) :
    Expressible (fun v => ∃! x, R (Sum.elim v (fun _ => x))) := by
  obtain ⟨f,h⟩ := p
  exact ⟨uniqueOne f, fun v => (uniqueOne_iff v f).trans (existsUnique_congr fun _ => h _)⟩

theorem parameters {n k : ℕ} {S : (Fin n ⊕ Fin k → M) → Prop}
    (h : Expressible S) (a : Fin n → M) :
    (Set.univ : Set M).Definable L {v | S (Sum.elim a v)} := by
  obtain ⟨f,hf⟩ := h
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨f.relabel (Sum.map (fun i => ⟨a i, Set.mem_univ _⟩) id), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, hf]
  rw [iff_eq_eq]
  apply congrArg S
  funext i
  cases i <;> rfl

end Code
end IU822Internal
