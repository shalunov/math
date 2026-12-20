module
public import SKLLikelihood

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
open ScalarCascade
variable {Γ β s q t u v a b m δ C : ℝ} {D : Kern} {hg : 0 < Γ} {hb : 0 < β}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

variable {M : ℕ → ℕ} {ρ : ProbabilityMeasure CloneRetained}
    {π : ProbabilityMeasure (GridSpace β)} {η : ProbabilityMeasure (R102RetainedGrid β)}

theorem sampled_top_le (hg : 0 < Γ) (a : atLastSite hg.le hb M π ρ η) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∀ (α : Measure ↥Band), IsProbabilityMeasure α →
      ∀ z, AdmissibleTop hb (x.1 (j,j)) α z →
      let X := shiftedMark (β^2/4) 0 (x.1 (j,j))
      continuumPrice Γ β X α = physicalF Γ β X → z.val ≤ cloneActualDualRadius hb x j := by
  filter_upwards [sampled_continuation_hit a] with x h
  intro j α i z hz X e
  obtain ⟨w,t,c⟩ := h j
  exact continuation_top_le hg hb hz t.2.2.1.1 (c α z hz e)

theorem sampled_top_midpoint (hg : 0 < Γ) (a : atLastSite hg.le hb M π ρ η) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∀ (α : Measure ↥Band), IsProbabilityMeasure α →
      ∀ z, AdmissibleTop hb (x.1 (j,j)) α z →
      let X := shiftedMark (β^2/4) 0 (x.1 (j,j))
      continuumPrice Γ β X α = physicalF Γ β X →
      z.val ≤ cloneActualDualRadius hb x j ∧
      cloneActualDualRadius hb x j ≤ cloneCanonicalLag Γ hb (x.1 (j,j)) (β/2) ∧
      ∀ w, retainedMark Γ hb (x.1 (j,j)) w → z.val ≤ profile Γ hb w (β/2) := by
  filter_upwards [sampled_top_le hg a,sampled_group_inputs a] with x h b
  intro j α i z hz X e
  obtain ⟨w,t,_⟩ := b j
  have r := h j α i z hz e
  have g := clone_same_ensemble_radius_to_midpoint (j:=j) t.1 z.property.2 (.inl r)
  exact ⟨g.1,g.2,fun _ bw => clone_same_ensemble_to_attached_midpoint t.1 bw z.property.2 (.inl r)⟩

theorem grid_top_midpoint (hg : 0 < Γ) (a : GridLimit hg.le hb π) :
    ∀ᵐ w ∂π.toMeasure, ∀ D ∈ optimizerSet β (physicalF Γ β) 0,
      unitProfile Γ hb w =ᵐ[clock2] D →
      ∀ (α : Measure ↥Band), IsProbabilityMeasure α → ∀ z, AdmissibleTop hb D α z →
        let X := shiftedMark (β^2/4) 0 D
        continuumPrice Γ β X α = physicalF Γ β X → z.val ≤ profile Γ hb w (β/2) := by
  filter_upwards [grid_continuation_hit a] with w hw
  intro D hd h α i z hz X e
  obtain ⟨s,hs,_,_,c⟩ := hw D hd h
  exact (continuation_top_le hg hb hz hs.1 (c α z hz e)).trans hs.2

theorem sampled_attached_witness (hg : 0 < Γ) (a : atLastSite hg.le hb M π ρ η) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ w : GridSpace β,
      physicalAt hg.le hb (fun n => M n + 1) ρ x j w ∧
      ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ z : ↥Band,
        AdmissibleTop hb (x.1 (j,j)) α z ∧
        continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
          physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) ∧
        z.val ≤ profile Γ hb w (β/2) := by
  filter_upwards [sampled_top_midpoint hg a,sampled_group_inputs a] with x h b
  intro j
  obtain ⟨w,t,_⟩ := b j
  obtain ⟨_,_,r,z,_,_,_,hz,e,_⟩ := t.2.2.2.2.2.2.1 (3/8) ⟨by norm_num,by norm_num⟩
  refine ⟨w,t,overlapMarginal r,?_,z,hz,e,?_⟩
  · infer_instance
  · exact (h j _ inferInstance _ hz e).2.2 w t.2.1

-- REPORTS
end SK
end
end
#check SK.sampled_top_le
#print axioms SK.sampled_top_le
#check SK.sampled_top_midpoint
#print axioms SK.sampled_top_midpoint
#check SK.grid_top_midpoint
#print axioms SK.grid_top_midpoint
#check SK.sampled_attached_witness
#print axioms SK.sampled_attached_witness
