module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.Model
@[expose] public section

noncomputable section
open MeasureTheory Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace Paper3
variable {n p : ℕ}

theorem hop_mul (A : Matrix (Spin n) (Spin n) ℝ) (x y : Spin n) :
    (transverse n * A) x y = ∑ i : Fin n, A (flip i x) y := by
  simp only [Matrix.mul_apply, transverse, Matrix.of_apply, Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]

abbrev KernelCol (n : ℕ) := Spin n → ℝ → ℝ
def tilted (Γ : ℝ) (g : Couplings n p) (y : Spin n) : KernelCol n :=
  fun x t => Real.exp (-t * U g x) * exp (gibbs t Γ g) x y
def edge (V : Spin n → ℝ) (Γ : ℝ) (x : Spin n) (i : Fin n) (s : ℝ) :=
  Γ * Real.exp (s * (V (flip i x) - V x))
def nextJump (V : Spin n → ℝ) (Γ : ℝ) (F : KernelCol n) : KernelCol n :=
  fun x t => ∫ s in (0:ℝ)..t, ∑ i, edge V Γ x i s * F (flip i x) s
def seed (y : Spin n) : KernelCol n := fun x _ => if x = y then 1 else 0

theorem tilted_deriv (Γ : ℝ) (g : Couplings n p) (y x : Spin n) (s : ℝ) :
    HasDerivAt (tilted Γ g y x)
    (∑ i, edge (U g) Γ x i s * tilted Γ g y (flip i x) s) s := by
  let A := diagonal (U g) + Γ • transverse n
  have eg (t : ℝ) : gibbs t Γ g = t • A := by unfold gibbs H; rw [neg_smul,smul_neg,neg_neg]
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)
  have hd : HasDerivAt (fun t : ℝ => exp (t • A) x y)
      ((A * exp (s • A)) x y) s :=
    (L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s))
  unfold tilted
  simp only [eg]
  have he := (((hasDerivAt_id' s).neg.mul_const (U g x)).exp).mul hd
  convert! he using 1
  let B := exp (s • A)
  have de : (A * B) x y = U g x * B x y + Γ * ∑ i, B (flip i x) y := by
    unfold A
    rw [add_mul, Matrix.add_apply, diagonal_mul, smul_mul_assoc, Matrix.smul_apply, hop_mul,smul_eq_mul]
  dsimp only [Pi.neg_apply]
  rw [show (A * exp (s • A)) x y = _ from de]
  have one (i : Fin n) : edge (U g) Γ x i s *
      (Real.exp (-s * U g (flip i x)) * B (flip i x) y) =
      Γ * Real.exp (-s * U g x) * B (flip i x) y := by
    unfold edge
    rw [← mul_assoc, mul_assoc Γ, ← Real.exp_add]
    congr 3
    ring
  dsimp only [B] at one
  simp_rw [one]
  rw [← mul_sum]
  dsimp only [B]
  ring

theorem tilted_cont (Γ : ℝ) (g : Couplings n p) (y x : Spin n) :
    Continuous (tilted Γ g y x) := continuous_iff_continuousAt.mpr fun s =>
  (tilted_deriv Γ g y x s).continuousAt

theorem edge_cont (V : Spin n → ℝ) (Γ : ℝ) (x : Spin n) (i : Fin n) :
    Continuous (edge V Γ x i) := by unfold edge; fun_prop

theorem integrand_cont (V : Spin n → ℝ) (Γ : ℝ) (x : Spin n) {F : KernelCol n}
    (h : ∀ z, Continuous (F z)) :
    Continuous (fun s => ∑ i, edge V Γ x i s * F (flip i x) s) :=
  continuous_finsetSum _ fun i _ => (edge_cont V Γ x i).mul (h _)

theorem next_cont (V : Spin n → ℝ) (Γ : ℝ) {F : KernelCol n}
    (h : ∀ z, Continuous (F z)) (x : Spin n) : Continuous (nextJump V Γ F x) := by
  have hc := integrand_cont V Γ x h
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

theorem duhamel (Γ : ℝ) (g : Couplings n p) (y : Spin n) :
    tilted Γ g y = seed y + nextJump (U g) Γ (tilted Γ g y) := by
  funext x t
  simp only [Pi.add_apply, nextJump]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => tilted_deriv Γ g y x s)
    ((integrand_cont _ _ _ (tilted_cont Γ g y)).intervalIntegrable _ _)]
  have hz : tilted Γ g y x 0 = seed y x t := by
    simp [tilted, gibbs, Matrix.one_apply, seed]
  rw [hz]; ring
end Paper3
