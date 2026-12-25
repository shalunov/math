import Codes
import Mathlib.ModelTheory.ElementarySubstructures

/-! A diagram satisfying the elementary substructure test in
`ind:thm:class` (Independent-Classes.tex, lines 76–90) is the diagram
of a genuine first-order elementary substructure. -/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace IU.Ch5

/-- Whenever the vocabulary of the diagrams includes every parameter-free
formula, the range of a realizing tuple is an elementary substructure in
the original language. This includes closure under nullary functions. -/
theorem elementary_realization {I M U : Type}
    (L : FirstOrder.Language.{0,0}) [L.Structure M] (T : Theory M I)
    (allDef : ∀ (α : Type) [Finite α] (P : (α → M) → Prop),
      (∅ : Set M).Definable L P → P ∈ T.D α)
    (q : Models T U) :
    ∃ f : U → M, Function.Injective f ∧ diagram T f = q.val ∧
      ∃ N : L.ElementarySubstructure M, (N : Set M) = Set.range f := by
  obtain ⟨f,inj,elem,eq⟩ := q.property
  -- Apply the witness test to the equation y = g(x).
  have closed {n : ℕ} (g : L.Functions n) : ClosedUnder g (Set.range f) := by
    intro x hx
    let P (w : Option (Fin n) → M) := w none = funMap g (w ∘ some)
    have hp : P ∈ T.D (Option (Fin n)) := by
      apply allDef
      refine Set.empty_definable_iff.mpr ?_
      refine ⟨(Term.var none).equal (Term.func g (fun i => Term.var (some i))), ?_⟩
      funext w
      apply propext
      exact (Formula.realize_equal (t₁ := Term.var none)
        (t₂ := Term.func g (fun i => Term.var (some i))) (x := w)).symm
    obtain ⟨z,hz,h⟩ := elem _ P hp x hx ⟨funMap g x,rfl⟩
    change z = funMap g x at h
    exact h ▸ hz
  let S : L.Substructure M := ⟨Set.range f,closed⟩
  refine ⟨f,inj,eq,⟨S,Substructure.isElementary_of_exists S ?_⟩,rfl⟩
  -- Mathlib places the witness last among the bound variables. Relabel
  -- that variable by `none`, leaving the original tuple in the other slots.
  intro n φ x a ha
  let r : Empty ⊕ Fin (n + 1) → Option (Fin n) :=
    Sum.elim Empty.elim (Fin.snoc some none)
  let ψ := φ.toFormula.relabel r
  have hψ : (fun w : Option (Fin n) → M => ψ.Realize w) ∈ T.D _ :=
    allDef _ _ (Set.empty_definable_iff.mpr ⟨ψ,rfl⟩)
  let v : Fin n → M := Subtype.val ∘ x
  have convert (b : M) :
      ψ.Realize (plug b v) ↔ φ.Realize default (Fin.snoc v b : _ → M) := by
    unfold ψ
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    have h₁ : plug b v ∘ r ∘ Sum.inl = (default : Empty → M) := by
      funext i
      exact Empty.elim i
    have h₂ : plug b v ∘ r ∘ Sum.inr = (Fin.snoc v b : _ → M) := by
      funext i
      cases i using Fin.lastCases <;> simp [r,plug]
    rw [Function.comp_assoc, Function.comp_assoc, h₁, h₂]
  obtain ⟨b,hb,h⟩ := elem _ _ hψ v (fun i => (x i).property) ⟨a,(convert a).mpr ha⟩
  exact ⟨⟨b,hb⟩,(convert b).mp h⟩

end IU.Ch5

#print axioms IU.Ch5.elementary_realization
