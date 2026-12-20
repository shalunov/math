module
public import SKDiagonalCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ] {V : P → ℝ}

def reweight (μ : Measure P) (V : P → ℝ) :=
  ENNReal.ofReal (expoZ μ V)⁻¹ • μ.withDensity (fun p => ENNReal.ofReal (Real.exp (V p)))

theorem reweight_real (h : Tame V) {A : Set P} (ma : MeasurableSet A) :
    (reweight μ V).real A = (∫ p in A, Real.exp (V p) ∂μ) / expoZ μ V := by
  rw [← integral_indicator_one ma,reweight,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul h.1.exp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),ENNReal.toReal_ofReal
      (inv_nonneg.mpr (expo_pos (μ:=μ) h).le),smul_eq_mul,div_eq_inv_mul,← integral_indicator ma]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  by_cases e : p ∈ A <;> simp [e,smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem reweight_prob (μ : Measure P) [IsProbabilityMeasure μ] (h : Tame V) :
    IsProbabilityMeasure (reweight μ V) := by
  have e := reweight_real (μ:=μ) h MeasurableSet.univ
  rw [setIntegral_univ,show (∫ p, Real.exp (V p) ∂μ) = expoZ μ V from rfl,
    div_self (expo_pos (μ:=μ) h).ne'] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩

theorem reweight_cost (μ : Measure P) [IsProbabilityMeasure μ] (h : Tame V) {b : ℝ}
    (u : ∀ p, |V p| ≤ b) : Costs (reweight μ V) μ (2*b) := by
  intro A ma
  have i := tame_int (μ:=μ) (tame_exp h)
  have l : Real.exp (-b) ≤ expoZ μ V := by
    simpa only [integral_const,probReal_univ,one_smul,expoZ] using
      integral_mono (integrable_const (Real.exp (-b))) i (fun p => Real.exp_le_exp.mpr (abs_le.mp (u p)).1)
  rw [reweight_real h ma,div_le_iff₀ (expo_pos (μ:=μ) h)]
  refine (integral_mono i.integrableOn (integrable_const (Real.exp b))
      (fun p => Real.exp_le_exp.mpr (abs_le.mp (u p)).2)).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l
    (mul_nonneg (Real.exp_pos _).le measureReal_nonneg))
  rw [mul_comm (Real.exp (2*b)),mul_assoc,← Real.exp_add,show 2*b + -b = b by ring]

-- REPORTS
end SK
end
end
#check SK.reweight_real
#print axioms SK.reweight_real
#check SK.reweight_prob
#print axioms SK.reweight_prob
#check SK.reweight_cost
#print axioms SK.reweight_cost
