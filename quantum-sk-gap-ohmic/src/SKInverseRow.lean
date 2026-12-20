module
public import SKMassSwap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

def invMass (μ : Measure P) (F : ι → P → ℝ) (g : ι → ℝ) :=
  expoZ μ (fun p => -2*rowNoise F g p)

theorem inverse_point (k : ∀ i, Tame (F i)) (g : ι → ℝ) :
    (rowMass μ F g)⁻¹ ^ 2 ≤ invMass μ F g := by
  have t := noise_tame k g
  have u := tame_mul (tame_const (-2)) t
  have p : 0 < rowMass μ F g := expo_pos t
  have h : (∫ q, rowNoise F g q ∂μ) ≤ Real.log (rowMass μ F g) :=
    (Real.le_log_iff_exp_le p).mpr (exp_center_le (tame_int t) (tame_int (tame_exp t)))
  refine le_trans ?_ (exp_center_le (tame_int u) (tame_int (tame_exp u)))
  rw [integral_const_mul,← Real.log_le_iff_le_exp (by positivity : 0 < (rowMass μ F g)⁻¹ ^ 2),
    Real.log_pow,Real.log_inv]
  push_cast
  linarith

theorem inverse_mean (k : ∀ i, Tame (F i)) (r : ∀ p, rowDot F p p ≤ C) :
    Integrable (invMass μ F) (white ι) ∧ (∫ g, invMass μ F g ∂white ι) ≤ Real.exp (3*C) := by
  have v : Tame (fun p => 3*rowDot F p p) := tame_mul (tame_const 3)
    (pair_tame (dot_tame k) (r:=fun p => (p,p)) (measurable_id.prodMk measurable_id))
  have s := exp_swap (μ:=μ) (f:=fun g p => -2*rowNoise F g p)
    ((measurable_const (a:=(-2:ℝ))).mul (noise_meas k)) v (fun p => by
      rw [noise_scaled];congr 1;ring)
  refine ⟨s.1,s.2.trans_le ?_⟩
  refine (integral_mono (tame_int (μ:=μ) (tame_exp v)) (integrable_const (Real.exp (3*C))) ?_).trans_eq
    (by simp)
  exact fun p => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (r p) (by norm_num))

theorem inverse_trick {x y : ℝ} (p : 0 < x) (h : x⁻¹ ^ 2 ≤ y) {t : ℝ} (ht : 0 < t) :
    2*t*(-Real.log x) ≤ t^2*y + (x-1)^2 := by
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at b
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*t)).trans
  have e : x⁻¹-1 = x⁻¹*(1-x) := by field_simp
  rw [e]
  nlinarith [sq_nonneg (t*x⁻¹-(1-x)),mul_le_mul_of_nonneg_left h (sq_nonneg t)]

-- REPORTS
end SK
end
end
#check SK.inverse_point
#print axioms SK.inverse_point
#check SK.inverse_mean
#print axioms SK.inverse_mean
#check SK.inverse_trick
#print axioms SK.inverse_trick
