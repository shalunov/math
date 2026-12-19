module
public import Contact
@[expose] public section
/- Exact open goals for the first ordinary selector steps. These definitions
are isolated here so no theorem in Contact can use them as inputs. -/
noncomputable section
open Set Filter Topology
namespace EAC.ResultI
variable {n : ℕ}

def ClosedPrime (X : Set (Vec n)) :=
  X.Nonempty ∧
  (∀ z, (∀ f, Poly f → (∀ x ∈ X, f x = 0) → f z = 0) → z ∈ X) ∧
  ∀ f g, Poly f → Poly g → (∀ x ∈ X, f x * g x = 0) →
    (∀ x ∈ X, f x = 0) ∨ ∀ x ∈ X, g x = 0

def InitialComponent (V : Set (Point n)) (X : Set (Vec n)) :=
  X ⊆ infinity V ∧ ClosedPrime X ∧
  (∀ Y, X ⊆ Y → Y ⊆ infinity V → ClosedPrime Y → Y = X) ∧
  AtLeast X id 2 ∧ ¬ AtLeast X id 3 ∧
  ∀ x ∈ X, ∀ t : ℂ, t ≠ 0 → t • x ∈ X

def InitialExists :=
  ∀ {n} {V : Set (Point n)}, Surface V → Strict V → ∃ X, InitialComponent V X

def wt (a : Row n) (w : Fin n → ℝ) : ℝ := ∑ i, (a i : ℝ) * w i

/-- Trivial valuation, log-modulus convention, using all Laurent relations.
A unique maximum is forbidden. -/
def Trop (W : Set (Point n)) : Set (Fin n → ℝ) :=
  {w | ∀ m, ∀ a : Fin m → Row n, Function.Injective a → ∀ c : Fin m → ℂ, (∀ i, c i ≠ 0) →
    (∀ p ∈ W, ∑ i, c i * chi (a i) p.2 = 0) →
      ∀ i, ∃ j, j ≠ i ∧ wt (a i) w ≤ wt (a j) w}

def RegularFlat (W : Set (Point n)) (A : Rows 2 n) : Set (Fin n → ℝ) :=
  {w | w ∈ Trop W ∧ ∀ᶠ z in 𝓝 w, z ∈ Trop W ↔ ∀ i, wt (A i) z = 0}

def GoodDirection (W : Set (Point n)) (X : Set (Vec n)) :=
  ∃ A : Rows 2 n, Indep A ∧ Dominant X (addMap A) ∧ (RegularFlat W A).Nonempty

/-- The good-cone implication at 1331–1380, specialized to the model. -/
def GoodCone :=
  ∀ {n} {V W : Set (Point n)} {R} {X}, Surface V → Strict V → Request V R →
    FiberModel V R W → InitialComponent V X → FiberTest W X → GoodDirection W X

def OrdinarySheet (W : Set (Point n)) (X : Set (Vec n)) :=
  ∃ A : Rows 2 n, Indep A ∧ Dominant X (addMap A) ∧
  ∃ O : Set (Vec 2), IsOpen O ∧ ∃ s : Vec 2 → Vec n,
    (∀ u ∈ O, AnalyticAt ℂ s u ∧ s u ∈ X ∧ addMap A (s u) = u ∧
      ∀ᶠ x in 𝓝[X] (s u), s (addMap A x) = x) ∧
    ∃ B : Set (Fin 2 → ℝ), B.Nonempty ∧ IsOpen B ∧
    ∀ v ∈ B, let w := fun i => Complex.I * (v i : ℂ)
             w ∈ O ∧ (fun i => (s w i).re) ∈ closure (RegularFlat W A)

def OrdinaryContact :=
  ∀ {n} {V W : Set (Point n)} {R} {X}, Surface V → Strict V → Request V R →
    FiberModel V R W → InitialComponent V X → GoodDirection W X → OrdinarySheet W X

end EAC.ResultI
end
