module
public import SKCloneUniformFiniteDifference
public import SKClonePass12TerminalBiasLimit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical BoundedContinuousFunction
namespace SK

/-- A uniformly checked actual split-start prediction may be read
against the moving physical Pass12 bias law. This does not replace
the initial distributions by a limit inside a discontinuous test. -/
theorem clone_integrate_uniform_prediction {P : ℕ→ℝ→ℝ} {F : ℝ→ℝ}
    (hP : ∀ n,Measurable (P n)) (hPC : ∀ n x,|P n x|≤1)
    (hF : Continuous F) (hFC : ∀ x,|F x|≤1)
    (hconv : TendstoUniformly P F atTop)
    {η : ℕ→ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ} (hη : Tendsto η atTop (𝓝 ρ)) :
    Tendsto (fun n=>∫ y,P n y ∂(η n).toMeasure) atTop (𝓝 (∫ y,F y ∂ρ.toMeasure)) := by
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨F,hF⟩ 2 (fun x y=>by
    change dist (F x) (F y)≤2
    rw [Real.dist_eq,sub_eq_add_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg];linarith only [hFC x,hFC y]))
  have hWeak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hη G
  have hD : Tendsto (fun n=>(∫ y,P n y ∂(η n).toMeasure)-(∫ y,F y ∂(η n).toMeasure)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε=>?_ )
    filter_upwards [Metric.tendstoUniformly_iff.mp hconv (ε/2) (half_pos hε)] with n hn
    let μ := (η n).toMeasure
    have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (η n).toMeasure)
    have p : Integrable (P n) μ := tame_int ⟨hP n,1,hPC n⟩
    have f : Integrable F μ := tame_int ⟨hF.measurable,1,hFC⟩
    change dist ((∫ y,P n y ∂μ)-(∫ y,F y ∂μ)) 0<ε
    rw [Real.dist_eq,sub_zero,← integral_sub p f,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C:=ε/2) (ae_of_all _ fun x=>?_ )).trans_lt ?_
    · have h := hn x
      rw [Real.dist_eq,abs_sub_comm] at h
      rw [Real.norm_eq_abs]
      exact h.le
    · simpa only [probReal_univ,mul_one] using half_lt_self hε
  have h := hD.add hWeak
  change Tendsto (fun n=>((∫ y,P n y ∂(η n).toMeasure)-(∫ y,F y ∂(η n).toMeasure))+
    (∫ y,F y ∂(η n).toMeasure)) atTop (𝓝 (0+(∫ y,F y ∂ρ.toMeasure))) at h
  simpa only [sub_add_cancel,zero_add] using h

end SK
end
end
#print axioms SK.clone_integrate_uniform_prediction
