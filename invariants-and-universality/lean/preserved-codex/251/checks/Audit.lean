import IU251IdealPrime

open LS LS.IdealPrime LS.IdealPrime.Transport251 Function Set

#print LS.X
#print LS.P
#print LS.OneColumn
#print SmallIdeal
#print Assignment
#print ClassTest
#print DisjointCCC
#print Idealistic
#print EventualEquality
#print sigma254
#print ccc254
#print printed_251
#print axioms sigma254
#print axioms ccc254
#print axioms printed_251

#check (@printed_251 :
  ∀ {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Setoid Y}, Idealistic F →
    (∀ f : X OneColumn → Y, Measurable f → (∀ x y, P x y → F.r (f x) (f y)) →
      ∃ g : X OneColumn → X OneColumn,
        (Continuous g ∧ Injective g ∧ ∀ x y, P (g x) (g y) ↔ P x y) ∧
        ∃ y, ∀ x, F.r (f (g x)) y) ∧
    (∀ f : X ℕ → Y, Measurable f → (∀ x y, P x y → F.r (f x) (f y)) →
      ∃ g : X ℕ → X ℕ,
        (Continuous g ∧ Injective g ∧ ∀ x y, P (g x) (g y) ↔ P x y) ∧
        ∃ y, ∀ x, F.r (f (g x)) y) ∧
    (∀ f : X OneColumn → Y, Measurable f → (∀ x y, P x y → F.r (f x) (f y)) →
      ∃ g : X OneColumn → X OneColumn, Measurable g ∧
        (∀ x y, P (g x) (g y) ↔ P x y) ∧ ∃ y, MapsTo f (range g) {z | F.r y z}) ∧
    (∀ f : X ℕ → Y, Measurable f → (∀ x y, P x y → F.r (f x) (f y)) →
      ∃ g : X ℕ → X ℕ, Measurable g ∧
        (∀ x y, P (g x) (g y) ↔ P x y) ∧ ∃ y, MapsTo f (range g) {z | F.r y z}))
