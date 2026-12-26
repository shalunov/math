import GH.Profile

/-! Borel asymptotic dimension and asymptotic separation index in the
cover formulation. Taking the least applicable index among finitely
many choices decreases every monochromatic chain component. -/

namespace IUA11
variable {X : Type} [MeasurableSpace X]

def Dim (G : SimpleGraph X) (d : ℕ) :=
  ∀ r : ℕ, 1 ≤ r → ∃ (S : Fin (d+1) → Set X) (b : ℕ),
    (∀ i, MeasurableSet (S i)) ∧ (∀ x, ∃ i, x ∈ S i) ∧ ∀ i, GH.Bound G r (S i) b

def ASI (G : SimpleGraph X) (I : Type) :=
  ∀ r : ℕ, 1 ≤ r → ∃ S : I → Set X,
    (∀ i, MeasurableSet (S i)) ∧ (∀ x, ∃ i, x ∈ S i) ∧
      ∀ i v, {w | GH.F G r (S i) v w}.Finite
end IUA11
