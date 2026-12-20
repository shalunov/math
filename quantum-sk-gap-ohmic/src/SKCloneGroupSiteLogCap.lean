module
public import SKTHeatLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {I Ω P : Type} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace P]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure P) [IsProbabilityMeasure ν]

theorem clone_site_light_sum (F : I→Ω→ℝ) (hF : ∀ i,lightLog μ (F i)) (B : ℝ) :
    lightLog (Measure.pi (fun _ : I=>μ)) (fun z=>(∑ i,F i (z i))+B) := by
  apply light_add _ (light_const _ _)
  apply light_sum
  intro i
  exact light_pull (measurePreserving_eval (fun _ : I=>μ) i) (hF i)

theorem clone_site_heat_expectation (F : I→Ω→ℝ) (hF : ∀ i,lightLog μ (F i)) (B : ℝ) :
    (∫ z : I→Ω,(∑ i,F i (z i))+B ∂Measure.pi (fun _ : I=>μ)) =
      (∑ i,logDraw μ 0 (F i))+B := by
  have hI (i : I) : Integrable (fun z : I→Ω=>F i (z i)) (Measure.pi (fun _ : I=>μ)) :=
    light_int (light_pull (measurePreserving_eval (fun _ : I=>μ) i) (hF i))
  rw [integral_add (integrable_finsetSum _ fun i _=>hI i) (integrable_const _),
    integral_finsetSum _ (fun i _=>hI i),integral_const,probReal_univ,one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa [logDraw] using sampled_integral (measurePreserving_eval (fun _ : I=>μ) i) (hF i).1

theorem clone_site_heat_exponential (F : I→Ω→ℝ) (hF : ∀ i,lightLog μ (F i)) (m B : ℝ) :
    (∫ z : I→Ω,Real.exp (m*((∑ i,F i (z i))+B)) ∂Measure.pi (fun _ : I=>μ)) =
      Real.exp (m*((∑ i,logDraw μ m (F i))+B)) := by
  simp_rw [mul_add,Real.exp_add,Finset.mul_sum,Real.exp_sum]
  rw [integral_mul_const,integral_fintype_prod_eq_prod (fun i z=>Real.exp (m*F i z))]
  rw [show (∏ i,∫ z,Real.exp (m*F i z) ∂μ) =
    ∏ i,Real.exp (m*logDraw μ m (F i)) from Finset.prod_congr rfl (fun i _=>log_draw_mgf (hF i) m)]

/-- Heat upper for a *coupled-replica* site state: spatial
independence suffices, and no decomposition of the arbitrary
single-site continuation F across replicas is used. This replaces
the scalar-only Pass11 heat-vector step for grouped trees. -/
theorem clone_group_site_log_cap (F : I→Ω→ℝ) (hF : ∀ i,lightLog μ (F i))
    (m B : ℝ) {T : (I→Ω)×P→ℝ}
    (hT : lightLog ((Measure.pi (fun _ : I=>μ)).prod ν) T)
    (h : ∀ z,logCap ν m (fun p=>T (z,p)) ((∑ i,F i (z i))+B)) :
    logCap ((Measure.pi (fun _ : I=>μ)).prod ν) m T ((∑ i,logDraw μ m (F i))+B) := by
  simp only [logCap] at *
  split_ifs with hm
  · subst m
    simp only [if_true] at h
    rw [integral_prod _ (light_int hT),← clone_site_heat_expectation μ F hF B]
    exact integral_mono (light_int hT).integral_prod_left
      (light_int (clone_site_light_sum μ F hF B)) h
  simp only [if_neg hm] at h
  rw [integral_prod _ (hT.2 m),← clone_site_heat_exponential μ F hF m B]
  exact integral_mono (hT.2 m).integral_prod_left ((clone_site_light_sum μ F hF B).2 m) h

end SK
end
end
#print axioms SK.clone_group_site_log_cap
