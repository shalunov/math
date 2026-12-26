import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The cubic test, Theorem 15.10.1

We use the evaluation model of tensors. The ambient space of scalar functions is
convenient for extensionality. The span below uses *only* the displayed generators,
each alternating in the first two variables and linear in each variable.
-/
noncomputable section
universe u v

namespace IUCubic
variable {K : Type u} [Field K] {V W Z : Type v}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

def wedge (a b : Module.Dual K V) (x y : V) : K := a x * b y - a y * b x

def U (β : V →ₗ[K] V →ₗ[K] W) : Set (V → V → K) :=
  Set.range fun ℓ : Module.Dual K W => fun x y => ℓ (β x y)

def term (a b c : Module.Dual K V) (x y t : V) : K := wedge a b x y * c t

inductive Gen (S : Set (V → V → K)) : (V → V → V → K) → Prop
  | left {a b : Module.Dual K V} (h : wedge a b ∈ S) : Gen S (term a b a)
  | right {a b : Module.Dual K V} (h : wedge a b ∈ S) : Gen S (term a b b)
  | diff {a b c : Module.Dual K V} (h : wedge a b ∈ S) (g : wedge b c ∈ S) :
      Gen S (term a b c - term b c a)

def J (S : Set (V → V → K)) : Submodule K (V → V → V → K) :=
  Submodule.span K {d | Gen S d}

def T (β : V →ₗ[K] V →ₗ[K] W) (τ : W →ₗ[K] V →ₗ[K] Z)
    (χ : Module.Dual K Z) (x y t : V) : K := χ (τ (β x y) t)

/-- Coordinates in a splitting of the lower central filtration. F need not vanish. -/
structure Split (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
    (V W Z : Type v) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] where
  e : L ≃ₗ[K] V × W × Z
  β : V →ₗ[K] V →ₗ[K] W
  τ : W →ₗ[K] V →ₗ[K] Z
  F : V →ₗ[K] V →ₗ[K] Z
  span_β : Submodule.span K (Set.range fun p : V × V => β p.1 p.2) = ⊤
  br : ∀ x y : L, e ⁅x,y⁆ = (0, β (e x).1 (e y).1,
    F (e x).1 (e y).1 + τ (e x).2.1 (e y).1 - τ (e y).2.1 (e x).1)

end IUCubic
