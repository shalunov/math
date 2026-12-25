import Ultrapower
import Mathlib.ModelTheory.Ultraproducts

/-! Parameter-free first-order relations in the elementary extension used
for `ind:thm:class` (Independent-Classes.tex, lines 60–66). -/

open FirstOrder Filter

namespace IU.Ch5

/-- Countable realization on the Mathlib ultrapower. The relations defining
the diagram can be arbitrary parameter-free formulas of the original
language, including those quantifying outside the class. -/
theorem rich_firstOrder {I B : Type} [Nonempty B] (L : Language) [L.Structure B]
    (T : Theory ((hyperfilter ℕ : Filter ℕ).Product (fun _ => B)) I)
    (defined : ∀ (α : Type) [Finite α] (P : (α →
      (hyperfilter ℕ : Filter ℕ).Product (fun _ => B)) → Prop), P ∈ T.D α →
      ∃ φ : L.Formula α, ∀ x, P x ↔ φ.Realize x) :
    Rich T := by
  apply rich_of_ultrapower T (base := B)
    (Quotient.mk ((hyperfilter ℕ : Filter ℕ).productSetoid (fun _ => B)))
    Quotient.mk_surjective
  intro α _ P hp
  obtain ⟨φ, hφ⟩ := defined α P hp
  refine ⟨fun x => φ.Realize x, fun x => (hφ _).trans ?_⟩
  exact Language.Ultraproduct.realize_formula_cast
    (M := fun _ => B) (u := hyperfilter ℕ) φ x

end IU.Ch5

#print axioms IU.Ch5.rich_firstOrder
