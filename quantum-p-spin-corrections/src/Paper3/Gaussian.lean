module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Paper3
abbrev Spin (n : ℕ) := Fin n → Bool
abbrev Word (n p : ℕ) := Fin p → Fin n
abbrev Couplings (n p : ℕ) := Word n p → ℝ
variable {n p : ℕ}
def disorder (n p : ℕ) : Measure (Couplings n p) :=
  Measure.pi fun _ => gaussianReal 0 1
instance : IsProbabilityMeasure (disorder n p) := by unfold disorder; infer_instance

def spin (x : Spin n) (i : Fin n) : ℝ := if x i then 1 else -1
def overlap (x y : Spin n) : ℝ := (∑ i, spin x i * spin y i) / n
def monomial (x : Spin n) (w : Word n p) : ℝ := ∏ j, spin x (w j)
def coeff (x : Spin n) (w : Word n p) : ℝ :=
  Real.sqrt ((n:ℝ) / 2 / (n:ℝ)^p) * monomial x w
def U (g : Couplings n p) (x : Spin n) := ∑ w, coeff x w * g w

theorem card_spin : Fintype.card (Spin n) = 2 ^ n := by simp [Spin]
theorem overlap_self (hn : 0 < n) (x : Spin n) : overlap x x = 1 := by
  have h (i : Fin n) : spin x i * spin x i = 1 := by unfold spin; split <;> norm_num
  simp [overlap,h,hn.ne']

theorem gram (p : ℕ) (x y : Spin n) :
    ∑ w : Word n p, coeff x w * coeff y w = (n:ℝ)/2 * overlap x y ^ p := by
  let d : ℝ := (n:ℝ)/2/(n:ℝ)^p
  have hd : 0 ≤ d := by unfold d; positivity
  calc
    _ = ∑ w : Word n p, d * ∏ i, (spin x (w i) * spin y (w i)) := by
      apply sum_congr rfl
      intro w _
      rw [prod_mul_distrib]
      change (Real.sqrt d * monomial x w) * (Real.sqrt d * monomial y w) =
        d * (monomial x w * monomial y w)
      rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hd]
    _ = d * (∑ i, spin x i * spin y i) ^ p := by
      rw [← mul_sum, Fintype.sum_pow (fun i => spin x i * spin y i) p]
    _ = _ := by unfold d overlap; rw [div_pow]; ring

/-- Finite-dimensional Gaussian integration, including degenerate projections. -/
theorem gaussianLaplace (c : Couplings n p) :
    (∫ g, Real.exp (∑ w, c w * g w) ∂disorder n p) =
      Real.exp ((∑ w, c w ^ 2) / 2) := by
  simp_rw [Real.exp_sum]
  unfold disorder
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (c i * x)), Finset.sum_div, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  change mgf (fun x : ℝ => x) (gaussianReal 0 1) (c i) = _
  rw [mgf_fun_id_gaussianReal]
  simp

/-- Joint Laplace transform for arbitrary weighted visits to configurations. -/
theorem visitsLaplace {ι : Type} [Fintype ι] (x : ι → Spin n) (t : ι → ℝ) (p : ℕ) :
    (∫ g, Real.exp (∑ i, t i * U g (x i)) ∂disorder n p) =
    Real.exp ((n:ℝ)/4 * ∑ i, ∑ j, t i * t j * overlap (x i) (x j) ^ p) := by
  let c : Couplings n p := fun w => ∑ i, t i * coeff (x i) w
  have H (g : Couplings n p) : ∑ i, t i * U g (x i) = ∑ w, c w * g w := by
    simp only [U, c, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  simp_rw [H]
  rw [gaussianLaplace]
  congr 1
  have step (w : Word n p) : c w ^ 2 =
      ∑ i, ∑ j, (t i * t j) * (coeff (x i) w * coeff (x j) w) := by
    unfold c
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [step]
  rw [sum_comm]
  simp only [sum_div,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_div, ← mul_sum, gram]
  ring

theorem potentialLaplace (hn : 0 < n) (p : ℕ) (x : Spin n) (t : ℝ) :
    (∫ g, Real.exp (t * U g x) ∂disorder n p) = Real.exp ((n:ℝ) * t^2 / 4) := by
  simpa [overlap_self hn, sq, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (visitsLaplace (fun _ : Unit => x) (fun _ => t) p)
end Paper3
