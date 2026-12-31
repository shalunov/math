module
import Jaffe.Equivalence
open Set MeasureTheory
open InvariantsUniversality.InvariantChoice.ObservableOrder
open InvariantsUniversality.InvariantChoice.Jaffe

example {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (E : X → X → Prop) (h : Equivalence E)
    (a : AnalyticPresentedSet {z : X × X | E z.1 z.2})
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ (P : ObservableCoupling μ ν) (A : Set X),
      MeasurableSet A ∧ (∀ x y, E x y → (x ∈ A ↔ y ∈ A)) ∧
      P.law.real {z | E z.1 z.2}ᶜ = |μ.real A - ν.real A| ∧
      (∀ Q : ObservableCoupling μ ν,
        P.law.real {z | E z.1 z.2}ᶜ ≤ Q.law.real {z | E z.1 z.2}ᶜ) ∧
      ∀ B : Set X, MeasurableSet B → (∀ x y, E x y → (x ∈ B ↔ y ∈ B)) →
        |μ.real B - ν.real B| ≤ |μ.real A - ν.real A| :=
  conjecture_1_1 _ a h μ ν

#check conjecture_1_1
#check carried_iff
#check borel_conjecture_1_1
#print axioms InvariantsUniversality.InvariantChoice.CompleteComponents.printed_complete_components_10_6_2
