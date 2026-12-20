module
public import SKTFiniteBudget

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


theorem competitor_eventually (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (k : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∃ m : ℕ, 0 < m ∧ ∃ c : LeafCode m, trialPrice Γ β X k n c ≤
      (n:ℝ) * (scalarPrice Γ β X α k + ε) := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (meshFee β α k/ε))]
    with n hn en
  obtain ⟨m,hm,c,a⟩ := finite_competitor hg hb X α k hn
  refine ⟨m,hm,c,a.trans ?_⟩
  have e : meshFee β α k ≤ Real.sqrt n * ε := (div_le_iff₀ h).mp en
  rw [mul_add]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)).trans
  rw [← mul_assoc,Real.mul_self_sqrt (by positivity)]

theorem trial_approximation (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (k : ℕ) : TrialApproximation Γ β X α k :=
  fun _ h => (competitor_eventually hg hb X α k h).frequently

theorem exact_next10 {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β) :
    ∀ (X : Kern) (α : Measure ↥Band), IsProbabilityMeasure α → (∀ᵐ z ∂α, 0 ≤ z.val) →
      ∀ k, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ m : ℕ, 0 < m ∧ ∃ c : LeafCode m,
        trialPrice Γ β X k n c ≤ (n:ℝ)*(scalarPrice Γ β X α k + ε) :=
  fun X α _ _ k => trial_approximation hg hb X α k

theorem original_scalar_upper (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) : ScalarUpper Γ β X :=
  all_trial_upper hg hb (exact_next10 hg hb X)

variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem selected_scalar_equality (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ) :
    let X := shiftedMark (β^2/4) 0 D
    Tendsto (modelGain Γ β γ X N v) atTop (𝓝 (physicalF Γ β X)) ∧
    Tendsto (numeratorSteps Γ β X (overlapMarginal ρ)) atTop
      (𝓝 (physicalF Γ β X - β^2/4 * secondMass ρ)) :=
  selected_equality_of_trials hg hb e d s (trial_approximation hg hb _ _)

-- REPORTS
end SK
end
end
#check SK.competitor_eventually
#print axioms SK.competitor_eventually
#check SK.trial_approximation
#print axioms SK.trial_approximation
#check SK.exact_next10
#print axioms SK.exact_next10
#check SK.original_scalar_upper
#print axioms SK.original_scalar_upper
#check SK.selected_scalar_equality
#print axioms SK.selected_scalar_equality
