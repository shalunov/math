module
public import SKBathContact

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {P : Type} [MeasurableSpace P] {μ ν ρ : Measure P}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {b c : ℝ}

def Costs (μ ν : Measure P) (b : ℝ) :=
  ∀ A : Set P, MeasurableSet A → μ.real A ≤ Real.exp b * ν.real A

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem cost_chain (u : Costs μ ν b) (v : Costs ν ρ c) : Costs μ ρ (b+c) := by
  intro A a
  rw [Real.exp_add,mul_assoc]
  exact (u A a).trans (mul_le_mul_of_nonneg_left (v A a) (Real.exp_pos _).le)

theorem cost_prod (u : Costs μ ν b) (A : Set (P × P)) :
    (μ.prod μ).real A ≤ Real.exp (2*b) * (ν.prod ν).real A := by
  let r := ENNReal.ofReal (Real.exp b)
  have e : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have f : IsFiniteMeasure (r • ν) := by
    constructor
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact lt_top_iff_ne_top.mpr e
  have l : μ ≤ r • ν := by
    apply Measure.le_iff.mpr
    intro s m
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,show r.toReal = Real.exp b from
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact u s m
  have h := ENNReal.toReal_mono (measure_ne_top _ A) (Measure.prod_mono l l A)
  have a : ν.prod (r • ν) = r • ν.prod ν := by
    rw [← Measure.prod_swap (μ:=r • ν) (ν:=ν),Measure.prod_smul_left,Measure.map_smul _ measurable_swap.aemeasurable,
      Measure.prod_swap]
  rw [Measure.prod_smul_left,a,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,show r.toReal = Real.exp b from
      ENNReal.toReal_ofReal (Real.exp_pos _).le,← mul_assoc,← Real.exp_add,← two_mul] at h
  exact h

-- REPORTS
end SK
end
end
#check SK.cost_chain
#print axioms SK.cost_chain
#check SK.cost_prod
#print axioms SK.cost_prod
