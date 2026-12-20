module

public import SKFockGroundThirdLineExact
public import SKFockCutoffFourthMoment
public import SKFockCutoffWardWeakExact
public import SKCutoffWardMomentConvergence
public import SKFockBareUniform

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- Actual cutoff version in the exact canonical positive-oscillator
parameterization, not a fitted input line. -/
theorem CutoffGround.gibbsMixLaw_third_line_exact {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) :
    (∫ w, |w|^3 ∂b.gibbsMixLaw) =
      4*Γ^2*((∫ w, |w| ∂b.gibbsMixLaw)+2*∫ t, bareTime μ n t*b.gibbsMixLag t) := by
  have h := original_groundMixture_third_line_exact (cutoffGrid n) (cutoffGrid_pos n)
    Γ (oscillatorCoupling μ n) b.basis b.energy b.vec b.vec_exact b.eigen b.i₀ b.minimizing
  have hK : (fun t => ∑ l, (oscillatorCoupling μ n l)^2 * Transfer.free (cutoffGrid n l) t) =
      bareTime μ n := by
    funext t
    unfold bareTime oscillatorCoupling
    apply Finset.sum_congr rfl
    intro l _
    rw [Real.sq_sqrt (show 0≤cutoffWeight μ n l from measureReal_nonneg)]
  dsimp only at h
  have hKt (t : ℝ) : (∑ l, (oscillatorCoupling μ n l)^2 * Transfer.free (cutoffGrid n l) t) =
      bareTime μ n t := congrFun hK t
  simp_rw [hKt] at h
  exact h

private theorem prob_line_abs_le_one (ν : ProbabilityMeasure ℝ)
    (hn : ∀ᵐ w ∂(ν : Measure ℝ), 0≤w) (t : ℝ) : |Passive.line (ν : Measure ℝ) t|≤1 := by
  unfold Passive.line
  have h0 : ∀ᵐ w ∂(ν : Measure ℝ), 0≤Real.exp (-w*|t|) :=
    Eventually.of_forall (fun _ => Real.exp_nonneg _)
  rw [abs_of_nonneg (integral_nonneg_of_ae h0)]
  have hU : ∀ᵐ w ∂(ν : Measure ℝ), Real.exp (-w*|t|)≤1 :=
    hn.mono (fun w hw => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hw) (abs_nonneg _)))
  have hI := integral_mono_of_nonneg h0 (integrable_const (1:ℝ)) hU
  simpa only [integral_const,probReal_univ,smul_eq_mul,mul_one] using hI

/-- Exact third Ward identity retained on a true weak cutoff cluster.
The bare line and spin line may be different here; at the canonical
fixed point they are the same physical lag. The required matched cutoff
profile limit is explicitly kept separate from spectral compactness. -/
theorem original_cutoff_weak_third_line_exact (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w => 2/w) μ) (hMass : μ.real univ≤1)
    {Γ : ℝ} (b : ∀ n, CutoffGround μ Γ n) (φ : ℕ→ℕ)
    (hφ : Tendsto φ atTop atTop) {ν : ProbabilityMeasure ℝ}
    (hWeak : Tendsto (fun j => (b (φ j)).gibbsMixProbability) atTop (𝓝 ν))
    (hLag : ∀ t,Tendsto (fun j => (b (φ j)).gibbsMixLag t) atTop
      (𝓝 (Passive.line (ν : Measure ℝ) t))) :
    (∫ w, |w|^3 ∂(ν : Measure ℝ))=4*Γ^2*
      ((∫ w, |w| ∂(ν : Measure ℝ))+2*∫ t, Passive.line μ t*Passive.line (ν : Measure ℝ) t) := by
  have h₁ := weak_abs_moment_tendsto_of_next_cap 1 hWeak (4*Γ^2) (by positivity)
    (fun j => by
      change (∫⁻ w, ENNReal.ofReal (|w|^(1+1)) ∂(b (φ j)).gibbsMixLaw)≤_
      simpa only [Nat.reduceAdd,sq_abs] using (b (φ j)).gibbsMixLaw_ward_exact.le)
  simp only [pow_one] at h₁
  have h₃ := weak_abs_moment_tendsto_of_next_cap 3 hWeak
    (32*Γ^2*(Γ^2+(∫ w,2/w ∂μ)^2+2)) (by positivity)
    (fun j => (b (φ j)).gibbsMixLaw_fourth_cutoff_cap hpos hχ hMass)
  obtain ⟨e,he,hU⟩ := bareTime_global_uniform_bound μ hpos hχ
  have hK (t : ℝ) : Tendsto (fun j => bareTime μ (φ j) t) atTop (𝓝 (Passive.line μ t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(he.comp hφ) (gt_mem_nhds hε)] with j hj
    rw [Real.dist_eq,abs_sub_comm]
    exact (hU (φ j) t).trans_lt hj
  have hQ : Tendsto (fun j => ∫ t, bareTime μ (φ j) t*(b (φ j)).gibbsMixLag t) atTop
      (𝓝 (∫ t, Passive.line μ t*Passive.line (ν : Measure ℝ) t)) := by
    apply tendsto_integral_of_dominated_convergence (Passive.line μ)
    · intro j
      have := (b (φ j)).gibbsMixLaw_finite
      exact ((bareTime_continuous μ (φ j)).measurable.mul
        (b (φ j)).gibbsMixLag_measurable).aestronglyMeasurable
    · exact bareLine_integrable μ hpos hχ
    · intro j
      exact Eventually.of_forall fun t => by
        rw [norm_mul,Real.norm_of_nonneg (bareTime_nonneg μ (φ j) t),Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (bareTime_nonneg μ (φ j) t)
          (prob_line_abs_le_one (b (φ j)).gibbsMixProbability
            (b (φ j)).gibbsMixLaw_nonnegative_support t)).trans (bareTime_le_line μ (φ j) t hpos)
    · exact Eventually.of_forall fun t => (hK t).mul (hLag t)
  have hR : Tendsto (fun j => 4*Γ^2*((∫ w, |w| ∂(b (φ j)).gibbsMixLaw)+
      2*∫ t, bareTime μ (φ j) t*(b (φ j)).gibbsMixLag t)) atTop
      (𝓝 (4*Γ^2*((∫ w, |w| ∂(ν : Measure ℝ))+2*∫ t, Passive.line μ t*Passive.line (ν : Measure ℝ) t))) :=
    tendsto_const_nhds.mul (h₁.add (tendsto_const_nhds.mul hQ))
  have heq : Tendsto (fun j => ∫ w, |w|^3 ∂(b (φ j)).gibbsMixLaw) atTop
      (𝓝 (4*Γ^2*((∫ w, |w| ∂(ν : Measure ℝ))+2*∫ t, Passive.line μ t*Passive.line (ν : Measure ℝ) t))) := by
    refine hR.congr ?_
    intro j
    exact (b (φ j)).gibbsMixLaw_third_line_exact.symm
  exact tendsto_nhds_unique h₃ heq

end SKFock

#print axioms SKFock.CutoffGround.gibbsMixLaw_third_line_exact
#print axioms SKFock.original_cutoff_weak_third_line_exact
