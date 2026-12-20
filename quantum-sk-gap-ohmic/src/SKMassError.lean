module
public import SKSampleVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

theorem empirical_meas (k : ∀ i, Tame (F i)) (m : ℕ) :
    Measurable (fun t : (ι → ℝ) × (Fin m → P) => rowMass (flat m) (empiricalF F t.2) t.1) := by
  simp_rw [empirical_mass]
  exact (Finset.measurable_fun_sum _ fun i _ => ((noise_meas k).comp (f:=fun t :
    (ι → ℝ) × (Fin m → P) => (t.1,t.2 i)) (by fun_prop)).exp).div_const _

theorem error_product [NeZero m] (k : ∀ i, Tame (F i)) (r : ∀ p, rowDot F p p ≤ C) :
    Integrable (Function.uncurry (massError μ F)) ((white ι).prod (iidPaths μ m)) ∧
      (∫ x, ∫ g, massError μ F g x ∂white ι ∂iidPaths μ m) ≤ Real.exp C / m := by
  have w : Measurable (rowMass μ F) :=
    (noise_meas k).exp.stronglyMeasurable.integral_prod_right'.measurable
  have a : Measurable (Function.uncurry (massError (m:=m) μ F)) :=
    ((empirical_meas k m).sub (w.comp measurable_fst)).pow_const 2
  have u (g : ι → ℝ) : (∫ x, massError μ F g x ∂iidPaths μ m) ≤
      (∫ p, Real.exp (rowNoise F g p)^2 ∂μ) / m := by
    simp_rw [massError,empirical_mass]
    exact empirical_variance (tame_exp (noise_tame k g))
  obtain ⟨i,j⟩ := square_noise (μ:=μ) k r
  have t : Integrable (Function.uncurry (massError μ F)) ((white ι).prod (iidPaths μ m)) := by
    apply (integrable_prod_iff a.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun g => error_int k g m),?_⟩
    refine (i.div_const (m:ℝ)).mono' a.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with g
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have q (x : Fin m → P) : |massError μ F g x| = massError μ F g x := abs_of_nonneg (sq_nonneg _)
    simp only [Function.uncurry,Real.norm_eq_abs,q]
    exact u g
  refine ⟨t,?_⟩
  refine ((integral_prod_symm _ t).symm.trans (integral_prod _ t)).trans_le ?_
  refine (integral_mono t.integral_prod_left (i.div_const (m:ℝ)) u).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right j (Nat.cast_nonneg _)

-- REPORTS
end SK
end
end
#check SK.empirical_meas
#print axioms SK.empirical_meas
#check SK.error_product
#print axioms SK.error_product
