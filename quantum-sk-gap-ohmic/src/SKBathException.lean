module
public import SKConditionalLoss

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

theorem mean_exception {f : P → ℝ} {b : ℝ} {S : Set P} (j : Integrable f μ)
    (h : 0 ≤ b) (cap : ∀ᵐ x ∂μ, f x ≤ C)
    (out : ∀ x ∉ S, f x ≤ b) :
    (∫ x, f x ∂μ) ≤ b + μ.real S * C := by
  let T := toMeasurable μ S
  have m : MeasurableSet T := measurableSet_toMeasurable μ S
  have i := (integrable_const (μ:=μ) C).indicator m
  have u := integral_mono_ae j ((integrable_const b).add i) (by
    filter_upwards [cap] with x w
    change f x ≤ b + T.indicator (fun _ => C) x
    by_cases k : x ∈ T
    · rw [Set.indicator_of_mem k]
      linarith
    · rw [Set.indicator_of_notMem k,add_zero]
      exact out x (fun y => k (subset_toMeasurable μ S y)))
  simpa only [Pi.add_apply,integral_add (integrable_const b) i,integral_const,measure_univ,ENNReal.toReal_one,
    one_mul,integral_indicator_const C m,smul_eq_mul,T,measureReal_def,measure_toMeasurable] using u

theorem row_bad_bound {t : ℝ} (k : ∀ i, Tame (F i)) (r : ∀ p q, rowDot F p q ≤ C)
    {S : Set (P × P)} (e : ∀ z ∉ S, rowDot F z.1 z.2 ≤ t) :
    testedCov μ F ≤ Real.exp t - 1 + (μ.prod μ).real S * Real.exp C := by
  have j := tame_int (μ:=μ.prod μ) (tame_exp (dot_tame k))
  have b := mean_exception (S:=S) j (Real.exp_pos t).le
    (Eventually.of_forall fun z => Real.exp_le_exp.mpr (r z.1 z.2))
    (fun z l => Real.exp_le_exp.mpr (e z l))
  unfold testedCov expoZ
  linarith

theorem fst_pair_law {Q : Type} [MeasurableSpace Q] (μ : Measure P) (ν : Measure Q)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.map Prod.fst Prod.fst)
      ((μ.prod ν).prod (μ.prod ν)) (μ.prod μ) := by
  refine ⟨measurable_fst.prodMap measurable_fst,?_⟩
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst,
    (measurePreserving_fst (μ:=μ) (ν:=ν)).map_eq]

-- REPORTS
end SK
end
end
#check SK.mean_exception
#print axioms SK.mean_exception
#check SK.row_bad_bound
#print axioms SK.row_bad_bound
#check SK.fst_pair_law
#print axioms SK.fst_pair_law
