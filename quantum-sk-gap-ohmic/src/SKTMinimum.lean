module
public import SKTContinuum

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

variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}
variable {z : ↥Band} {hb : 0 < β} {S : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {η : ℝ → ProbabilityMeasure ℝ}

def continuumPrice (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) :=
  continuumNum Γ β X α + β^2/4 * (∫ z, z.val^2 ∂α)

theorem continuum_price (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    {α : Measure ↥Band} [IsProbabilityMeasure α] (h : ∀ᵐ z ∂α, 0 ≤ z.val) :
    Tendsto (scalarPrice Γ β X α) atTop (𝓝 (continuumPrice Γ β X α)) := by
  exact ((numerator_continuum hg hb X α).add ((unround_penalty h).const_mul (β^2/4))).congr'
    (Eventually.of_forall fun k => (scalar_price Γ β X k).symm)

theorem continuum_upper (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    {α : Measure ↥Band} [IsProbabilityMeasure α] (h : ∀ᵐ z ∂α, 0 ≤ z.val) :
    physicalF Γ β X ≤ continuumPrice Γ β X α :=
  ge_of_tendsto (continuum_price hg hb X h)
    (Eventually.of_forall (original_scalar_upper hg hb X α inferInstance h))

theorem selected_minimum (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ) :
    let X := shiftedMark (β^2/4) 0 D
    continuumPrice Γ β X (overlapMarginal ρ) = physicalF Γ β X ∧
    ∀ α : Measure ↥Band, IsProbabilityMeasure α → (∀ᵐ z ∂α, 0 ≤ z.val) →
      continuumPrice Γ β X (overlapMarginal ρ) ≤ continuumPrice Γ β X α := by
  intro X
  have h := tendsto_nhds_unique (numerator_continuum hg hb X (overlapMarginal ρ))
    (selected_scalar_equality hg hb e d s).2
  have j : continuumPrice Γ β X (overlapMarginal ρ) = physicalF Γ β X := by
    rw [continuumPrice,h,secondMass,sub_add_cancel]
  exact ⟨j,fun α _ a => j.le.trans (continuum_upper hg hb X a)⟩

theorem actual_point_trial (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) [IsProbabilityMeasure α]
    (u : ↥Band) (p : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ k, TrialApproximation Γ β X (pointMove α u t) k := by
  have := move_prob (α:=α) u p
  exact trial_approximation hg hb X _

theorem segment_min (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (u : ↥Band) (v : 0 ≤ u.val) :
    let X := shiftedMark (β^2/4) 0 D
    IsMinOn (fun t => continuumPrice Γ β X (pointMove (overlapMarginal ρ) u t))
      (Set.Icc (0:ℝ) 1) 0 := by
  intro X t ht
  change continuumPrice Γ β X (pointMove (overlapMarginal ρ) u 0) ≤ continuumPrice Γ β X (pointMove (overlapMarginal ρ) u t)
  rw [move_start]
  exact (selected_minimum hg hb e d s).2 _ (move_prob u ht) (move_positive a v _)

-- REPORTS
end SK
end
end
#check SK.continuum_price
#print axioms SK.continuum_price
#check SK.continuum_upper
#print axioms SK.continuum_upper
#check SK.selected_minimum
#print axioms SK.selected_minimum
#check SK.actual_point_trial
#print axioms SK.actual_point_trial
#check SK.segment_min
#print axioms SK.segment_min
