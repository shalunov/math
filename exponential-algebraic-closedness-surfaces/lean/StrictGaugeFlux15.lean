module
public import StrictGaugeDerivative15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n k r : ℕ}

/-- A change of trivialization by units in directions annihilated by P does
not change the actual, single-valued logarithms of absolute values. -/
theorem logHeight_gauge (P : Matrix (Fin r) (Fin n) ℂ) (A : Rows n k) (kill : P * castOrders A = 0)
    (h : Fin k → Vec d → ℂ) (g : Fin n → Vec d → ℂ) (t : Vec d)
    (gn : ∀ i, g i t ≠ 0) (hn : ∀ a, h a t ≠ 0) (b : Fin r) :
    logHeight (P b) (gauge A h g) t = logHeight (P b) g t := by
  have lg (i) : ((Real.log ‖gauge A h g i t‖ : ℝ) : ℂ) =
    (Real.log ‖g i t‖ : ℂ) + ∑ a, (A i a : ℂ)*(Real.log ‖h a t‖ : ℂ) := by
    rw [gauge,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (gn i))
      (norm_ne_zero_iff.mpr (mon_torus A hn i))]
    change ((Real.log ‖g i t‖ + Real.log ‖chi (A i) (fun a => h a t)‖ : ℝ) : ℂ) = _
    rw [log_chi _ _ hn]; simp [wt,logvec]
  unfold logHeight
  simp_rw [lg,mul_add]
  rw [Finset.sum_add_distrib,add_eq_left]
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro a _
  rw [←Finset.sum_mul]
  have ez : (∑ i, P b i * (A i a : ℂ)) = 0 := congrFun (congrFun kill b) a
  have ew : (∑ i, 2 * P b i * (A i a : ℂ)) = 0 := by
    simp only [mul_assoc,←Finset.mul_sum,ez,mul_zero]
  rw [ew,zero_mul]

theorem invariantForm_gauge (P : Matrix (Fin r) (Fin n) ℂ) (A : Rows n k) (kill : P * castOrders A = 0)
    (h : Fin k → Vec d → ℂ) (g : Fin n → Vec d → ℂ) (t : Vec d)
    (hg : ∀ i, DifferentiableAt ℂ (g i) t) (hh : ∀ a, DifferentiableAt ℂ (h a) t)
    (gn : ∀ i, g i t ≠ 0) (hn : ∀ a, h a t ≠ 0) :
    invariantForm P (gauge A h g) t = invariantForm P g t := by
  ext v; rw [invariantForm_apply,invariantForm_apply]
  apply congrArg Matrix.det; ext a b
  exact gauge_row_derivative P A kill h g b t (v a) hg hh gn hn

theorem testedFlux_gauge (ψ : Vec (d+1) → ℂ) (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (A : Rows n k) (kill : P * castOrders A = 0)
    (h : Fin k → Vec (d+1) → ℂ) (g : Fin n → Vec (d+1) → ℂ) (t : Vec (d+1))
    (hg : ∀ i, DifferentiableAt ℂ (g i) t) (hh : ∀ a, DifferentiableAt ℂ (h a) t)
    (gn : ∀ i, g i t ≠ 0) (hn : ∀ a, h a t ≠ 0) :
    testedFlux ψ P (gauge A h g) t = testedFlux ψ P g t := by
  let Q : Matrix (Fin d) (Fin n) ℂ := fun b => P b.succ
  have qk : Q * castOrders A = 0 := by
    ext b a; exact congrFun (congrFun kill b.succ) a
  have l := logHeight_gauge P A kill h g t gn hn 0
  have f := invariantForm_gauge P A kill h g t hg hh gn hn
  have q := invariantForm_gauge Q A qk h g t hg hh gn hn
  unfold testedFlux
  apply Finset.sum_congr rfl; intro j _
  apply congrArg (fun z : ℂ => (-1 : ℂ)^j.val * dZ ψ t (axis j) * z)
  unfold cofactorFlux
  change logHeight (P 0) (gauge A h g) t * (invariantForm Q (gauge A h g) t) _ * _ = _
  rw [l,f,q]
  
end EAC.ResultI.StrictCone
end
