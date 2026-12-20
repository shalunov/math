module
public import SKProjectedLogFloor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open MeasureTheory Finset Set ProbabilityTheory Filter
open scoped Classical
namespace SK
namespace ProjectedOverlap

variable {P I : Type} [MeasurableSpace P] [Fintype I]

/-- Finite spin source comparison. The all-signed linear MGF is
dominated by the nonnegative-field one if each zero-bias product
moment is nonnegative. The exact finite GKS premise is explicit. -/
theorem finite_Ising_abs_field (ν : Measure P) [IsProbabilityMeasure ν]
    (σ : P→I→ℝ) (hσ : Measurable σ) (hspin : ∀ p j,σ p j=1 ∨ σ p j= -1)
    (hGKS : ∀ A : Finset I,0≤∫ p,∏ j∈A,σ p j ∂ν) (w : I→ℝ) :
    (∫ p,Real.exp (∑ j,w j*σ p j) ∂ν)≤∫ p,Real.exp (∑ j,|w j| *σ p j) ∂ν := by
  let m (A : Finset I) := ∫ p,∏ j∈A,σ p j ∂ν
  let c (v : I→ℝ) (A : Finset I) := (∏ j∈A,Real.sinh (v j))*
    (∏ j∈(Finset.univ\A),Real.cosh (v j))
  have hs (p : P) (j : I) (v : ℝ) : Real.exp (v*σ p j) =
      Real.sinh v*σ p j+Real.cosh v := by
    rcases hspin p j with h|h
    · rw [h,mul_one,mul_one,Real.sinh_eq,Real.cosh_eq]
      ring
    · rw [h,mul_neg_one,mul_neg_one,Real.sinh_eq,Real.cosh_eq]
      ring
  have hZ (v : I→ℝ) (p : P) : Real.exp (∑ j,v j*σ p j) =
      ∑ A∈(Finset.univ : Finset I).powerset,c v A * ∏ j∈A,σ p j := by
    rw [Real.exp_sum]
    simp_rw [hs]
    rw [Finset.prod_add]
    simp only [c,Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  have ht (A : Finset I) : Tame (fun p=>∏ j∈A,σ p j) := by
    refine ⟨Finset.measurable_fun_prod _ (fun j _=>(measurable_pi_apply j).comp hσ),
      1,fun p=>?_⟩
    rw [Finset.abs_prod]
    have h (j : I) : |σ p j|=1 := (hspin p j).elim
      (fun e=>by rw [e];norm_num) (fun e=>by rw [e];norm_num)
    simp_rw [h]
    simp
  have hc (v : I→ℝ) (A : Finset I) :
      Integrable (fun p=>c v A * ∏ j∈A,σ p j) ν :=
    (tame_int (ht A)).const_mul _
  have intZ (v : I→ℝ) : (∫ p,Real.exp (∑ j,v j*σ p j) ∂ν) =
      ∑ A∈(Finset.univ : Finset I).powerset,c v A*m A := by
    simp_rw [hZ]
    rw [integral_finsetSum _ (fun A _=>hc v A)]
    simp_rw [integral_const_mul,m]
  rw [intZ w,intZ (fun j=>|w j|)]
  apply Finset.sum_le_sum
  intro A _
  apply mul_le_mul_of_nonneg_right _ (hGKS A)
  have hS (x : ℝ) : |Real.sinh x|=Real.sinh |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (show 0≤Real.sinh x by rw [← Real.sinh_zero];exact Real.sinh_le_sinh.mpr h)]
    · have h' : Real.sinh x≤0 := by simpa using Real.sinh_le_sinh.mpr h
      rw [abs_of_nonpos h,abs_of_nonpos h',Real.sinh_neg]
  have hC (x : ℝ) : |Real.cosh x|=Real.cosh |x| := by
    rw [abs_of_nonneg ((Real.cosh_pos _).le),Real.cosh_abs]
  calc
    c w A ≤ |c w A| := le_abs_self _
    _ = c (fun j=>|w j|) A := by simp only [c,abs_mul,Finset.abs_prod,hS,hC]

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.finite_Ising_abs_field
