module
public import SKTUniform

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def freeMoment (μ : Measure P) (f : P → ℝ) (d : ℝ) := logDraw μ d f

omit [IsProbabilityMeasure μ] in
theorem light_interior (a : lightLog μ f) (d : ℝ) : d ∈ interior (integrableExpSet f μ) := by
  have e : integrableExpSet f μ = Set.univ := Set.eq_univ_of_forall fun d => a.2 d
  simp [e]

theorem moment_slope (a : lightLog μ f) : freeMoment μ f = dslope (cgf f μ) 0 := by
  funext d
  by_cases h : d=0
  · subst d
    rw [dslope_same,deriv_cgf_zero (light_interior a _)]
    simp [freeMoment,logDraw]
  rw [freeMoment,logDraw,if_neg h,dslope_of_ne _ h,slope_def_field]
  simp [cgf,mgf]

theorem moment_diff (a : lightLog μ f) (d : ℝ) : DifferentiableAt ℝ (freeMoment μ f) d := by
  rw [moment_slope a]
  by_cases h : d=0
  · subst d
    obtain ⟨p,hp⟩ := analyticAt_cgf (light_interior a 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt
  exact (differentiableAt_dslope_of_ne h).mpr
    (analyticAt_cgf (light_interior a d)).differentiableAt

theorem moment_product (μ : Measure P) [IsProbabilityMeasure μ] (f : P → ℝ) :
    cgf f μ = fun d => d * freeMoment μ f d := by
  funext d
  by_cases h : d=0
  · simp [cgf,mgf,h]
  rw [freeMoment,logDraw,if_neg h,mul_div_cancel₀ _ h]
  rfl

theorem moment_first (a : lightLog μ f) :
    deriv (cgf f μ) = fun d => freeMoment μ f d + d*deriv (freeMoment μ f) d := by
  funext d
  rw [moment_product]
  simpa only [one_mul] using
    ((hasDerivAt_id' d).fun_mul (moment_diff a d).hasDerivAt).deriv

theorem moment_zero_deriv (a : lightLog μ f) :
    HasDerivAt (freeMoment μ f) (((∫ y, f y ^ 2 ∂μ) - (∫ y, f y ∂μ)^2)/2) 0 := by
  have j := moment_diff a 0
  have p : DifferentiableAt ℝ (deriv (freeMoment μ f)) 0 := by
    rw [moment_slope a]
    obtain ⟨_,b⟩ := analyticAt_cgf (light_interior a 0)
    exact b.has_fpower_series_dslope_fslope.analyticAt.deriv.differentiableAt
  have e := (j.hasDerivAt.add ((hasDerivAt_id' (0:ℝ)).mul p.hasDerivAt)).deriv
  have h := iteratedDeriv_two_cgf (light_interior a 0)
  rw [iteratedDeriv_succ,iteratedDeriv_one,deriv_cgf_zero (light_interior a 0)] at h
  rw [moment_first a] at h
  simp only [zero_mul,Real.exp_zero,mul_one,mgf,integral_const,probReal_univ,
    one_smul,div_one] at h
  change deriv (fun d => freeMoment μ f d + d*deriv (freeMoment μ f) d) 0 = _ at e
  rw [e] at h
  have eq : ((∫ y, f y ^ 2 ∂μ) - (∫ y, f y ∂μ)^2)/2 = deriv (freeMoment μ f) 0 := by linarith
  rw [eq]
  exact j.hasDerivAt

-- REPORTS
end SK
end
end
#check SK.light_interior
#print axioms SK.light_interior
#check SK.moment_slope
#print axioms SK.moment_slope
#check SK.moment_diff
#print axioms SK.moment_diff
#check SK.moment_product
#print axioms SK.moment_product
#check SK.moment_first
#print axioms SK.moment_first
#check SK.moment_zero_deriv
#print axioms SK.moment_zero_deriv
