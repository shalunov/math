module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod

public section

/-!
# Minkowski’s Product Conjecture in Dimensions up to 50

An arbitrary translate of a lattice of covolume one contains a point whose
absolute coordinate product is at most 2⁻ⁿ. Here n ranges from one through
fifty. The determinant in the first two statements allows any covolume.

The formulation of the first theorem is adapted from the Left to Solve
statement credited to @tushargupta-hy, restricted to this dimension range.
See NOTICE and the project README for provenance and the relation to
the September 2026 working draft of Ordentlich, Weiss and Klartag.
-/

open Matrix Finset MeasureTheory
namespace MinkowskiProduct

/-- The product bound for every lattice shift.

For any nonsingular real matrix A in dimensions one through fifty, one integer
vector brings the product of all coordinate errors down to at most the
covolume divided by two to the power n. -/
theorem product50 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 50)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0) (c : Fin n → ℝ) :
    ∃ x : Fin n → ℤ, ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  by sorry

/-- All equality cases for Minkowski’s product bound.

No integer vector beats the threshold strictly if and only if a positive
rescaling of the rows and corresponding target coordinates gives an integer
matrix of determinant plus or minus one and half-integer targets. -/
theorem equality50 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 50)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0) (c : Fin n → ℝ) :
    (∀ x : Fin n → ℤ, |A.det| / 2^n ≤ ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i|) ↔
      ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ |(diagonal d * A).det| = 1 ∧
      (∀ i j, ∃ k : ℤ, d i * A i j = k) ∧ (∀ i, ∃ k : ℤ, d i * c i = (k:ℝ) + 1/2) :=
  by sorry

/-- The sharp mean-square distance bound for stable lattices.

Stability is the condition on Gram determinants below: no independent family
of lattice vectors spans a parallelepiped of volume below one. The integral
averages the squared distance from A x to the lattice over a parameter box
of volume one. Equality means an integral unimodular change of basis gives
an orthogonal matrix. -/
theorem stable_sharp50 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 50)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : |A.det| = 1)
    (hstable : ∀ r : ℕ, 1 ≤ r → r < n → ∀ U : Matrix (Fin n) (Fin r) ℝ,
      (∀ i j, ∃ a : ℤ, U i j = a) →
      let G := (A*U)ᵀ * (A*U)
      G.det ≠ 0 → 1 ≤ G.det) :
    let m := ∫ x in {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioc 0 1},
      ⨅ z : Fin n → ℤ, ∑ i, (∑ j, A i j * (x j - (z j : ℝ))) ^ 2
    m ≤ (n:ℝ) / 12 ∧ (m = (n:ℝ) / 12 ↔
      ∃ U : Matrix (Fin n) (Fin n) ℝ, (∀ i j, ∃ a : ℤ, U i j = a) ∧
        |U.det| = 1 ∧ (A*U)ᵀ * (A*U) = 1) :=
  by sorry

end MinkowskiProduct
