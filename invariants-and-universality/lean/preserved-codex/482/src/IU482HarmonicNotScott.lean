import IU482HarmonicNotClassifiable
import IUScottDiagramToRelModel

open InvariantsUniversality.HomogeneousHost

namespace InvariantsUniversality.MarkedFreeze.G12

/-- A Scott classifier would yield a relational classifier with symbols indexed by
arity and bit number. -/
theorem harmonicE2_not_scottIsomorphic :
    ¬ ∃ f : (ℕ → Bool) → Scott.Diagram, Measurable f ∧
      ∀ x y, harmonicE2 x y ↔ Scott.Isomorphic (f x) (f y) := by
  rintro ⟨f, hf, hclass⟩
  obtain ⟨c, hc, hcode⟩ := scottDiagram_to_relModel
  exact harmonicE2_not_relIso (Prod.fst : ℕ × ℕ → ℕ)
    ⟨c ∘ f, hc.comp hf, fun x y => (hclass x y).trans (hcode (f x) (f y))⟩

theorem harmonicE2_not_scottClassifiable (E : Setoid (ℕ → Bool))
    (hE : ∀ x y, E.r x y ↔ harmonicE2 x y) : ¬ Scott.Classifiable E := by
  rintro ⟨f, hf, hclass⟩
  exact harmonicE2_not_scottIsomorphic
    ⟨f, hf, fun x y => (hE x y).symm.trans (hclass x y)⟩

end InvariantsUniversality.MarkedFreeze.G12
