module

public import SKWordLimit
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section


noncomputable section
open Matrix NormedSpace Micro
open scoped Matrix.Norms.Operator
namespace SK.PhysicalRenewal.Mehl

/-- Change of basis in a genuine finite invariant prefix. It need
not be unitary for the gauged (nonorthogonal) energy eigenvectors. -/
theorem r102_gauge_finite_exp {k : ℕ} (C : (SK.SpinMat k)ˣ)
    (e : Cube k→ℝ) (t : ℝ) :
    exp (t • ((C:SK.SpinMat k) * diagonal (fun i=>(e i:ℂ)) * (↑C⁻¹:SK.SpinMat k))) =
      (C:SK.SpinMat k) * diagonal (fun i=>(Real.exp (t*e i):ℂ)) * (↑C⁻¹:SK.SpinMat k) := by
  classical
  have ds : t • diagonal (fun i=>(e i:ℂ)) = diagonal (fun i : Cube k=>((t*e i:ℝ):ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [Algebra.smul_def]
    · simp [h]
  have a : t • ((C:SK.SpinMat k)*diagonal (fun i=>(e i:ℂ))*(↑C⁻¹:SK.SpinMat k)) =
      (C:SK.SpinMat k) * (t • diagonal (fun i=>(e i:ℂ))) * (↑C⁻¹:SK.SpinMat k) := by
    rw [mul_smul_comm,smul_mul_assoc]
  rw [a,ds,Matrix.exp_units_conj,Matrix.exp_diagonal,Pi.exp_def]
  simp only [←ofReal_exp_ℝ_ℝ,←Real.exp_eq_exp_ℝ]

/-- Once the physical finite Hermitian compression has been explicitly
diagonalized in a real orthonormal basis, its exact heat trace is the
sum of the scalar exponentials to which spectral Jensen applies. -/
theorem r102_gauge_finite_exp_trace {k : ℕ} (C : (SK.SpinMat k)ˣ)
    (e : Cube k→ℝ) (t : ℝ) :
    SK.realTr (exp (t • ((C:SK.SpinMat k)*diagonal (fun i=>(e i:ℂ))*(↑C⁻¹:SK.SpinMat k)))) =
      ∑ i : Cube k,Real.exp (t*e i) := by
  classical
  unfold SK.realTr
  rw [r102_gauge_finite_exp,Matrix.trace_mul_cycle,Units.inv_mul,one_mul,
    Matrix.trace_diagonal]
  simp only [Complex.re_sum,Complex.ofReal_re]

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_finite_exp
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_finite_exp_trace
