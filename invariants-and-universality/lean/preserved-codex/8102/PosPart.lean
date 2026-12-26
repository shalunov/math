import Mathlib.Probability.ProductMeasure

open Set MeasureTheory

namespace FD

abbrev Part (X : ℕ → Type) (A : Set ℕ) := ∀ i : A, X i.val

variable {X : ℕ → Type} {A B : Set ℕ}

def rest (h : B ⊆ A) (x : Part X A) : Part X B :=
  fun i => x ⟨i.val, h i.property⟩

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))

noncomputable def law (A : Set ℕ) : Measure (Part X A) :=
  Measure.infinitePi (fun i : A => μ i.val)

instance law_prob [∀ i, IsProbabilityMeasure (μ i)] (A : Set ℕ) :
    IsProbabilityMeasure (law μ A) := by
  unfold law
  infer_instance

#print axioms law_prob

end FD
