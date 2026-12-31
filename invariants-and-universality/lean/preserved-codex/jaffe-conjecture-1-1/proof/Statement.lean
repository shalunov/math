module
import Jaffe.Equivalence
import all IUObservableCuts1052Stock
open Set MeasureTheory
open InvariantsUniversality.InvariantChoice.ObservableOrder
open InvariantsUniversality.InvariantChoice.Jaffe

universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable (E : X → X → Prop) (h : Equivalence E)
variable (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

-- A real presentation and ordinary membership in a single set.
include h in
example (a : {z : X × X | E z.1 z.2} = ∅ ∨
    ∃ f : (ℕ → ℕ) → X × X, Measurable f ∧ range f = {z | E z.1 z.2}) :
    ∃ (P : ObservableCoupling μ ν) (A : Set X),
      MeasurableSet A ∧ (∀ x y, E x y → (x ∈ A ↔ y ∈ A)) ∧
      P.law.real {z | E z.1 z.2}ᶜ = |μ.real A - ν.real A| ∧
      (∀ Q : ObservableCoupling μ ν,
        P.law.real {z | E z.1 z.2}ᶜ ≤ Q.law.real {z | E z.1 z.2}ᶜ) ∧
      ∀ B : Set X, MeasurableSet B → (∀ x y, E x y → (x ∈ B ↔ y ∈ B)) →
        |μ.real B - ν.real B| ≤ |μ.real A - ν.real A| :=
  conjecture_1_1 {z | E z.1 z.2} a h μ ν

include h in
example (a : AnalyticPresentedSet {z : X × X | E z.1 z.2}) :
    (∃ P : ObservableCoupling μ ν, P.law {z | E z.1 z.2}ᶜ = 0) ↔
    ∀ B : Set X, MeasurableSet B → (∀ x y, E x y → (x ∈ B ↔ y ∈ B)) → μ B = ν B :=
  carried_iff _ a h μ ν

#check conjecture_1_1
#check carried_iff
#check completed_events
#check compatible_iff
#check three_edge
#print ObservableCoupling
#print AnalyticPresentedSet
#print axioms conjecture_1_1
#print axioms carried_iff
#print axioms completed_events
#print axioms compatible_iff
#print axioms three_edge
#check borel_conjecture_1_1
#print axioms borel_conjecture_1_1
