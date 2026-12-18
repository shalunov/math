module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Finite-order corrections to the quantum random-energy limit

The model uses independent unit Gaussian coordinates on ordered p-tuples of sites
and a transverse spin-flip field. Expectation applies to the logarithm of the
partition function divided by the number of spins; the trace is normalized by
2 to that number. At fixed positive inverse temperature and field, take volume
limits at fixed p before the large-p limit. The statement records both types of
volume existence in the article and all three strict-branch correction
coefficients. In particular, it does not claim volume convergence at each
fixed odd p in the frozen branch or an expansion at a phase boundary.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace Paper3

/-- Spin configurations, ordered interaction words, and their Gaussian coordinates. -/
abbrev Spin (n : ℕ) := Fin n → Bool
abbrev Word (n p : ℕ) := Fin p → Fin n
abbrev Couplings (n p : ℕ) := Word n p → ℝ
variable {n p : ℕ}
def disorder (n p : ℕ) : Measure (Couplings n p) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The ±1 spin observable. -/
def spin (x : Spin n) (i : Fin n) : ℝ := if x i then 1 else -1

/-- Ordered-word interaction monomial, coefficient and physical diagonal potential. -/
def monomial (x : Spin n) (w : Word n p) : ℝ := ∏ j, spin x (w j)
def coeff (x : Spin n) (w : Word n p) : ℝ :=
  Real.sqrt ((n:ℝ) / 2 / (n:ℝ)^p) * monomial x w
def U (g : Couplings n p) (x : Spin n) := ∑ w, coeff x w * g w

/-- Flip one spin. -/
def flip (i : Fin n) (x : Spin n) : Spin n := fun j => if j = i then !(x j) else x j

/-- Sum of all one-spin flips, as a matrix. -/
def transverse (n : ℕ) : Matrix (Spin n) (Spin n) ℝ :=
  Matrix.of fun x y => ∑ i : Fin n, if flip i x = y then (1:ℝ) else 0

/-- Hamiltonian, Gibbs exponent, normalized trace, and quenched pressure per spin. -/
def H (Γ : ℝ) (g : Couplings n p) : Matrix (Spin n) (Spin n) ℝ :=
  -(diagonal (U g) + Γ • transverse n)
def gibbs (β Γ : ℝ) (g : Couplings n p) := (-β) • H Γ g
def Z (β Γ : ℝ) (g : Couplings n p) := trace (exp (gibbs β Γ g)) / (2:ℝ)^n
def pressure (n p : ℕ) (β Γ : ℝ) : ℝ :=
  (∫ g, Real.log (Z β Γ g) ∂disorder n p) / n

/-- Classical REM scale and its piecewise pressure. -/
def a := Real.sqrt (Real.log 2)
def rem (β : ℝ) := if β ≤ 2*a then β^2/4 else β*a - Real.log 2

/-- Free quantum pressure and the three strict-phase coefficient formulas. -/
def free (β Γ : ℝ) := Real.log (Real.cosh (β*Γ))
def kappa (β Γ : ℝ) := Γ * Real.tanh (β*Γ)
def quantum1 (β Γ : ℝ) := β / (4 * kappa β Γ)
def quantum2 (β Γ : ℝ) :=
  β * (Γ^2 - kappa β Γ ^ 2) / (4 * kappa β Γ ^ 3) +
  ((β*Γ) * Real.tanh (β*Γ) + (β*Γ)^2 / Real.cosh (β*Γ)^2) / (32 * kappa β Γ ^ 4)
def frozen1 (β Γ : ℝ) := β * Γ^2 / (2*a)

/-- Fixed-p volume convergence and the lower and upper volume envelopes. -/
def volumeLimit (β Γ : ℝ) (p : ℕ) :=
  ∃ z : ℝ, Tendsto (fun n : ℕ => pressure n p β Γ) atTop (𝓝 z)
def lower (β Γ : ℝ) (p : ℕ) := liminf (fun n : ℕ => pressure n p β Γ) atTop
def upper (β Γ : ℝ) (p : ℕ) := limsup (fun n : ℕ => pressure n p β Γ) atTop

/-- The full strict-branch theorem, with the volume limit before the order limit. -/
def StrictThermalPressure : Prop :=
  ∀ β Γ : ℝ, 0 < β → 0 < Γ →
  (∀ p : ℕ, 2 ≤ p → BddAbove (Set.range (fun n => pressure n p β Γ)) ∧
                       BddBelow (Set.range (fun n => pressure n p β Γ))) ∧
  (∀ p : ℕ, 2 ≤ p → Even p → volumeLimit β Γ p) ∧
  ((free β Γ > rem β ∨ (free β Γ < rem β ∧ β < 2*a)) →
    ∀ᶠ p in atTop, volumeLimit β Γ p) ∧
  ∀ Φ : ℕ → ℝ, (∀ p, Φ p = lower β Γ p ∨ Φ p = upper β Γ p) →
  (free β Γ > rem β →
    Tendsto (fun p : ℕ => (p:ℝ)^2 * (Φ p - free β Γ - quantum1 β Γ / p))
      atTop (𝓝 (quantum2 β Γ))) ∧
  (free β Γ < rem β → β < 2*a →
    Tendsto (fun p : ℕ => (p:ℝ) * (Φ p - β^2/4)) atTop (𝓝 (Γ^2))) ∧
  (free β Γ < rem β → β > 2*a →
    Tendsto (fun p : ℕ => (p:ℝ) * (Φ p - (β*a-Real.log 2))) atTop (𝓝 (frozen1 β Γ)))

end Paper3

/-- The exact strict thermal pressure theorem for the defined Hamiltonian. -/
theorem Paper3.Palomar.strictThermalPressure : Paper3.StrictThermalPressure := by
  sorry
