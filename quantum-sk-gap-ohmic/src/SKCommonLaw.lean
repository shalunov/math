module
public import SKScalarSeries
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n k : ℕ} {β Γ : ℝ}

def powerLaw (n : ℕ) : Measure (PowerDraw n) :=
  Measure.infinitePi (fun k => tensorLaw n (k+1))
instance (n : ℕ) : IsProbabilityMeasure (powerLaw n) := by unfold powerLaw;infer_instance

theorem power_eval (n k : ℕ) :
    MeasurePreserving (fun g : PowerDraw n => g k) (powerLaw n) (tensorLaw n (k+1)) :=
  measurePreserving_eval_infinitePi (fun j => tensorLaw n (j+1)) k

theorem power_independent (n : ℕ) :
    iIndepFun (fun k (g : PowerDraw n) => g k) (powerLaw n) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S B hB
  rw [show (⋂ i ∈ S, (fun g : PowerDraw n => g i) ⁻¹' B i) =
      Set.pi (S : Set ℕ) B by ext;simp]
  unfold powerLaw
  rw [Measure.infinitePi_pi _ hB]
  refine prod_congr rfl fun i hi => ?_
  rw [← (power_eval n i).map_eq,Measure.map_apply (power_eval n i).measurable (hB i hi)]
  rfl

theorem common_average (hn : 0 < n) :
    (∀ᵐ g ∂powerLaw n, Summable (fun k => randomBill k g)) ∧
    Integrable extraBill (powerLaw n) ∧ (∫ g, extraBill g ∂powerLaw n) ≤
      2*(2*Real.exp (-(n:ℝ))) := by
  apply series_price _ randomBill (fun k => bill_meas k n) random_pos
  · intro k
    exact ((power_eval n k).integrable_comp_of_integrable (bill_int hn (k+1))).const_mul _
  intro k
  unfold randomBill
  have a := power_eval n k
  have m := (bill_int hn (k+1)).1
  rw [← a.map_eq] at m
  rw [integral_const_mul,← integral_map a.measurable.aemeasurable m,a.map_eq]
  exact mul_le_mul_of_nonneg_left (bill_average hn _) (by positivity)

def missingPowers (n : ℕ) := {g : PowerDraw n | ¬ Summable (fun k => randomBill k g)}
def badPowers (n : ℕ) := missingPowers n ∪ {g : PowerDraw n | 1 ≤ extraBill g}

theorem power_rate (hn : 0 < n) :
    (powerLaw n).real (badPowers n) ≤ 4 * Real.exp (-(n:ℝ)) := by
  obtain ⟨a,b,c⟩ := common_average hn
  have h : (powerLaw n) (missingPowers n) = 0 := ae_iff.mp a
  have q := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun g => tsum_nonneg (fun k => random_pos k g)) b 1
  rw [one_mul] at q
  refine (measureReal_union_le _ _).trans ?_
  rw [measureReal_def,h,ENNReal.toReal_zero,zero_add]
  exact q.trans (c.trans_eq (by ring))

-- REPORTS
end SK
end
end
#check SK.power_eval
#print axioms SK.power_eval
#check SK.power_independent
#print axioms SK.power_independent
#check SK.common_average
#print axioms SK.common_average
#check SK.power_rate
#print axioms SK.power_rate
