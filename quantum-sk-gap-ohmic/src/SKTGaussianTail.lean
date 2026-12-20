module
public import SKTRegular

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def tailUnit := (Real.sqrt (2 * Real.pi))⁻¹

theorem tail_positive : 0 < tailUnit := by unfold tailUnit; positivity

theorem unit_tail {h : ℝ} (a : 0 ≤ h) :
    tailUnit * Real.exp (-(h+1)^2/2) ≤ 1 - (gaussianReal 0 1).real (Set.Iic h) := by
  conv_rhs => rw [← probReal_univ (μ:=gaussianReal 0 1),← measureReal_compl measurableSet_Iic,Set.compl_Iic]
  apply le_trans _ (measureReal_mono (show Set.Ioc h (h+1) ⊆ Set.Ioi h from fun _ e => e.1))
  rw [Measure.real_def,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  let v := tailUnit * Real.exp (-(h+1)^2/2)
  have e : (∫ _x in Set.Ioc h (h+1), v) = v := by
    rw [setIntegral_const,Real.volume_real_Ioc]
    simp
  refine e.ge.trans (setIntegral_mono_on (integrableOn_const (by simp))
    (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc ?_)
  intro x hx
  simp only [v,tailUnit,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ (a.trans hx.1.le) hx.2 2))
      (by norm_num))) tail_positive.le

def lowCube (b : ℕ) (h : ℝ) : Set (Fin b → ℝ) :=
  Set.univ.pi fun _ => Set.Iic h

theorem lowCube_meas (b : ℕ) (h : ℝ) : MeasurableSet (lowCube b h) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Iic

theorem lowCube_mass (b : ℕ) (h : ℝ) :
    (white (Fin b)).real (lowCube b h) = (gaussianReal 0 1).real (Set.Iic h)^b := by
  rw [Measure.real_def,lowCube,white,Measure.pi_pi,ENNReal.toReal_prod]
  simp [Measure.real_def]

theorem lowCube_bound (b : ℕ) {h : ℝ} (a : 0 ≤ h) :
    (white (Fin b)).real (lowCube b h) ≤
      Real.exp (b * -(tailUnit * Real.exp (-(h+1)^2/2))) := by
  rw [lowCube_mass,Real.exp_nat_mul]
  apply pow_le_pow_left₀ measureReal_nonneg
  exact le_trans (by linarith [unit_tail a]) (Real.add_one_le_exp _)

-- REPORTS
end SK
end
end
#check SK.tail_positive
#print axioms SK.tail_positive
#check SK.unit_tail
#print axioms SK.unit_tail
#check SK.lowCube_meas
#print axioms SK.lowCube_meas
#check SK.lowCube_mass
#print axioms SK.lowCube_mass
#check SK.lowCube_bound
#print axioms SK.lowCube_bound
