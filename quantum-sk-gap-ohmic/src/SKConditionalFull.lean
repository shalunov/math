module
public import SKJointLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

theorem profile_integral (hl : GridLimit hg hb μ) {ι : Type} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc 0 β) {P : (ι → ℝ) → ℝ} (hp : Continuous P) :
    Integrable (fun z => P (fun i => profile Γ hb z (u i))) (μ : Measure _) := by
  obtain ⟨C,hC⟩ := (show IsCompact (cubeRange ι) from isCompact_Icc).exists_bound_of_continuousOn
    hp.continuousOn
  refine (integrable_const C).mono' (hp.measurable.comp
    (measurable_pi_lambda _ fun _ => profile_meas ..)).aestronglyMeasurable ?_
  filter_upwards [grid_good hl] with z hz
  exact hC _ ⟨fun i => (profile_bound hg hz (hu i)).1,fun i => (profile_bound hg hz (hu i)).2⟩

theorem conditional_reflection (hl : GridLimit hg hb μ) {r : ℕ} {ι : Type} [Fintype ι]
    (t a : Fin r → ℝ) (u : ι → ℝ) (ht : ∀ i, t i ∈ Icc 0 (β/2))
    (hu : ∀ i, u i ∈ Icc 0 (β/2)) {P : (ι → ℝ) → ℝ} (hp : Continuous P) :
    Integrable (fun z => P (fun i => profile Γ hb z (u i)) ^ 2 *
      hankel (profile Γ hb z) t a) (μ : Measure _) ∧
    0 ≤ ∫ z, P (fun i => profile Γ hb z (u i)) ^ 2 *
      hankel (profile Γ hb z) t a ∂(μ : Measure _) := by
  constructor
  · let v : ι ⊕ Fin r × Fin r → ℝ := Sum.elim u (fun ij => t ij.1+t ij.2)
    let F := fun x : ι ⊕ Fin r × Fin r → ℝ => P (fun i => x (.inl i)) ^ 2 *
      ∑ i, ∑ j, a i * a j * x (.inr (i,j))
    have f : Continuous F := ((hp.comp (continuous_pi fun _ => continuous_apply _)).pow 2).mul
      (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (continuous_apply _))
    have e : ∀ i, v i ∈ Icc 0 β := by
      rintro (i|⟨i,j⟩)
      · exact ⟨(hu i).1,(hu i).2.trans (half_le_self hb.le)⟩
      exact ⟨add_nonneg (ht i).1 (ht j).1,show t i+t j ≤ β by linarith [(ht i).2,(ht j).2]⟩
    exact profile_integral hl v e f
  exact integral_nonneg_of_ae ((conditional_hankel hl).mono fun z hz =>
    mul_nonneg (sq_nonneg _) (hz r t a ht))

-- REPORTS
end SK
end
end
#check SK.profile_integral
#print axioms SK.profile_integral
#check SK.conditional_reflection
#print axioms SK.conditional_reflection
