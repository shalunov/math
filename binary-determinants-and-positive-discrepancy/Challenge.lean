module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sets
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! # Positive discrepancy: exact criterion and sharp growth

An edge is split evenly by the red set R if exactly half its vertices
belong to R. The obstruction and the matrix test use independent data:
no hypergraph occurs in the latter and no matrix in the former.
-/

namespace UniformDiscrepancy

open Matrix Filter
open scoped Topology

/-- There is a finite family of m distinct N-element sets with no common bisection. -/
def Obstruction (N m : ℕ) : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (U : Finset V) (E : Finset (Finset V)),
    E.card = m ∧ (∀ e ∈ E, e ⊆ U) ∧ (∀ e ∈ E, e.card = N) ∧
      ∀ R ⊆ U, ∃ e ∈ E, 2 * (R ∩ e).card ≠ N

/-- Minimum number of edges in an N-uniform hypergraph of positive discrepancy. -/
noncomputable def f (N : ℕ) : ℕ := if N = 0 then 0 else sInf {m | Obstruction N m}

/-- Multiplication by d clears the denominators of this nonnegative rational vector. -/
def Clears {J : Type} (p : J → ℚ) (d : ℕ) : Prop :=
  ∃ w : J → ℕ, ∀ j, (w j : ℚ) = (d : ℚ) * p j

/-- For a positive d, some nonsingular binary square matrix of order at most s
has a strictly positive inverse image of the all-ones vector with least common
denominator d. Matrix entries are natural numbers bounded by one. -/
def Occurs (s d : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (D : J → J → ℕ), Fintype.card J ≤ s ∧
    let A : Matrix J J ℤ := Matrix.of fun i j => (D i j : ℤ)
    let p := (A.map (Int.castRingHom ℚ))⁻¹ *ᵥ (fun _ => (1 : ℚ))
    (∀ i j, D i j ≤ 1) ∧ A.det ≠ 0 ∧ (∀ j, 0 < p j) ∧
      Clears p d ∧ ∀ m, Clears p m → d ∣ m

/-- A nonnegative rational solution of Bx = 1. -/
def Solves {I J : Type} [Fintype J] (B : I → J → ℕ) (x : J → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (B i j : ℚ) * x j = 1

/-- At most s rows, any finite number of columns. There must be a unique
nonnegative rational solution, of least common denominator d. -/
def Rectangular (s d : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I)
    (B : I → J → ℕ) (x : J → ℚ), Fintype.card I ≤ s ∧ (∀ i j, B i j ≤ 1) ∧
    Solves B x ∧ (∀ y, Solves B y → y = x) ∧
    Clears x d ∧ ∀ m, Clears x m → d ∣ m

/-- Minimum number of rows realizing the given positive denominator. -/
noncomputable def t (d : ℕ) : ℕ :=
  if d = 0 then 0 else sInf {s | 0 < s ∧ Rectangular s d}

/-- Least positive integer that does not divide n. All three minima are
assigned the harmless value zero at zero. -/
noncomputable def firstMissing (n : ℕ) : ℕ :=
  if n = 0 then 0 else sInf {d | 0 < d ∧ ¬ d ∣ n}

/-- The test for all edge sizes. Every family with at most s edges can be
bisected exactly when N is divisible by 2d for each eligible denominator d. -/
theorem exact_criterion {N s : ℕ} (hn : 0 < N) (hs : 0 < s) :
    (¬ ∃ m ≤ s, Obstruction N m) ↔ ∀ d, 0 < d → Occurs s d → 2 * d ∣ N := by
  sorry

/-- Allowing rectangular matrices or zeros in the solution does not lower
the minimum row count. Every positive denominator occurs. -/
theorem matrix_reduction {s d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    0 < t d ∧ (Rectangular s d ↔ t d ≤ s) ∧ (Occurs s d ↔ t d ≤ s) := by
  sorry

/-- The edge minimum is attained. For even edge size 2n it is the smallest
row count realizing a denominator that fails to divide n. -/
theorem exact_minimum {n : ℕ} (hn : 0 < n) :
    Obstruction n (f n) ∧ (∀ m, Obstruction n m → f n ≤ m) ∧
    (∃ d, 0 < d ∧ ¬ d ∣ n ∧ t d = f (2 * n)) ∧
    ∀ d, 0 < d → ¬ d ∣ n → f (2 * n) ≤ t d := by
  sorry

/-- A gcd identity and the sum inequality for every pair of positive sizes. -/
theorem gcd_and_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    f (Nat.gcd a b) = min (f a) (f b) ∧ min (f a) (f b) ≤ f (a + b) := by
  sorry

/-- Sharp growth of the minimum order over every positive denominator, not
just a subsequence of special denominators. Logarithms are natural. -/
theorem denominator_limit :
    Tendsto (fun d : ℕ => (t d : ℝ) * Real.log (Real.log d) / Real.log d) atTop (𝓝 2) := by
  sorry

/-- For even edge size 2n, the normalization uses the first nondivisor of n.
It is this nondivisor, not merely the edge size, that must tend to infinity. -/
theorem discrepancy_limit {α : Type*} {F : Filter α} (n : α → ℕ)
    (h : Tendsto (fun x => firstMissing (n x)) F atTop) :
    Tendsto (fun x => (f (2 * n x) : ℝ) * Real.log (Real.log (firstMissing (n x))) /
      Real.log (firstMissing (n x))) F (𝓝 2) := by
  sorry

/-- The same leading constant when using the first nondivisor of 2n itself. -/
theorem discrepancy_limit_full {α : Type*} {F : Filter α} (n : α → ℕ)
    (h : Tendsto (fun x => firstMissing (2 * n x)) F atTop) :
    Tendsto (fun x => (f (2 * n x) : ℝ) * Real.log (Real.log (firstMissing (2 * n x))) /
      Real.log (firstMissing (2 * n x))) F (𝓝 2) := by
  sorry

end UniformDiscrepancy
