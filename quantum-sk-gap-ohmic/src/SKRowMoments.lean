module
public import SKMarkedSelection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

def rowNoise (F : ι → P → ℝ) := gScore (fun _ => 0) F 1 (renorm 1)
def rowDot (F : ι → P → ℝ) (p q : P) := ∑ i, F i p * F i q
def rowMass (μ : Measure P) (F : ι → P → ℝ) (g : ι → ℝ) :=
  expoZ μ (rowNoise F g)

theorem noise_tame (k : ∀ i, Tame (F i)) (g : ι → ℝ) : Tame (rowNoise F g) :=
  score_tame (tame_const 0) k _ _ _

theorem noise_meas (k : ∀ i, Tame (F i)) : Measurable (Function.uncurry (rowNoise F)) :=
  score_joint (tame_const 0) k _ _

omit [MeasurableSpace P] in
theorem noise_formula (F : ι → P → ℝ) (g : ι → ℝ) (p : P) :
    rowNoise F g p = (∑ i, F i p * g i) - rowDot F p p/2 := by
  simp only [rowNoise,rowDot,gScore,renorm,Pi.one_apply,one_pow,one_mul,zero_add,sum_add_distrib,
    ← Finset.mul_sum,mul_comm (g _)]
  ring

theorem white_laplace (a : ι → ℝ) (c : ℝ) :
    (∫ g, Real.exp ((∑ i, a i*g i)+c) ∂white ι) =
      Real.exp ((∑ i, a i^2)/2 + c) := by
  have h (i : ι) :
      (∫ z : ℝ, Real.exp (a i*z) ∂gaussianReal 0 1) = Real.exp (a i^2/2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) (a i)
  simp_rw [Real.exp_add,integral_mul_const,Real.exp_sum,white]
  rw [integral_fintype_prod_eq_prod (fun i (z : ℝ) => Real.exp (a i*z)), Finset.sum_div,Real.exp_sum]
  congr 1
  exact prod_congr rfl fun i _ => h i

omit [MeasurableSpace P] in
theorem noise_scaled (F : ι → P → ℝ) (p : P) (u : ℝ) :
    (∫ g, Real.exp (u * rowNoise F g p) ∂white ι) =
      Real.exp ((u^2-u)*rowDot F p p/2) := by
  simp_rw [noise_formula,mul_sub u,Finset.mul_sum,← mul_assoc u,sub_eq_add_neg]
  rw [white_laplace (fun i => u*F i p)]
  simp only [mul_pow,← Finset.mul_sum,rowDot]
  simp only [sq]
  congr 1;ring

omit [MeasurableSpace P] in
theorem noise_average (F : ι → P → ℝ) (p : P) :
    (∫ g, Real.exp (rowNoise F g p) ∂white ι) = 1 := by
  simpa using noise_scaled F p 1

omit [MeasurableSpace P] in
theorem noise_pair (F : ι → P → ℝ) (p q : P) :
    (∫ g, Real.exp (rowNoise F g p+rowNoise F g q) ∂white ι) = Real.exp (rowDot F p q) := by
  have e (g : ι → ℝ) : rowNoise F g p+rowNoise F g q =
      (∑ i, (F i p+F i q)*g i)+(-(rowDot F p p+rowDot F q q)/2) := by
    simp only [noise_formula,add_mul,sum_add_distrib];ring
  simp_rw [e]
  rw [white_laplace (fun i => F i p+F i q)]
  congr 1
  simp only [rowDot,add_sq,sum_add_distrib, mul_assoc,← Finset.mul_sum]
  simp only [sq]
  ring

-- REPORTS
end SK
end
end
#check SK.noise_tame
#print axioms SK.noise_tame
#check SK.noise_meas
#print axioms SK.noise_meas
#check SK.noise_formula
#print axioms SK.noise_formula
#check SK.white_laplace
#print axioms SK.white_laplace
#check SK.noise_scaled
#print axioms SK.noise_scaled
#check SK.noise_average
#print axioms SK.noise_average
#check SK.noise_pair
#print axioms SK.noise_pair
