module
public import SKLRetained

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

theorem original_attached_midpoint (Γ β : ℝ) (hg : 0 < Γ) (hb : 0 < β) :
    ∃ (N : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained) (x : CloneRetained)
      (j : ℕ) (w : GridSpace β), physicalAt hg.le hb N ρ x j w ∧
      ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ (z : ↥Band),
        AdmissibleTop hb (x.1 (j,j)) α z ∧
        continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
          physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) ∧
        z.val ≤ profile Γ hb w (β/2) := by
  obtain ⟨π,k,_⟩ := grid_compact hg.le hb id tendsto_id
  obtain ⟨M,ρ,η,a,_⟩ := same_physical_attachment k
  obtain ⟨x,c⟩ := (sampled_attached_witness hg a).exists
  exact ⟨_,ρ,x,0,c 0⟩

theorem original_sampled_caps (hg : 0 < Γ) (hb : 0 < β)
    {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
    (a : retainedAlong hg.le hb N i ρ) (j : ℕ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ w, physicalAt hg.le hb N ρ x j w →
      ∀ (α : Measure ↥Band) (_ : IsProbabilityMeasure α) (z : ↥Band),
        AdmissibleTop hb (x.1 (j,j)) α z →
        continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
          physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) →
        z.val ≤ cloneActualDualRadius hb x j := by
  filter_upwards [retained_top_le hg a] with x hx
  exact fun _ _ => hx j

theorem retained_top_midpoint (hg : 0 < Γ) (hb : 0 < β)
    {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
    (a : retainedAlong hg.le hb N i ρ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∀ (α : Measure ↥Band) (_ : IsProbabilityMeasure α) (z : ↥Band),
      AdmissibleTop hb (x.1 (j,j)) α z →
      continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
        physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) →
      z.val ≤ cloneActualDualRadius hb x j ∧
      cloneActualDualRadius hb x j ≤ cloneCanonicalLag Γ hb (x.1 (j,j)) (β/2) ∧
      ∀ w, retainedMark Γ hb (x.1 (j,j)) w → z.val ≤ profile Γ hb w (β/2) := by
  filter_upwards [retained_top_le hg a,sampled_physical a] with x hx b
  intro j α i z hz e
  have r := hx j α i z hz e
  have g := clone_same_ensemble_radius_to_midpoint (j:=j) b z.property.2 (.inl r)
  exact ⟨g.1,g.2,fun _ bw => clone_same_ensemble_to_attached_midpoint b bw z.property.2 (.inl r)⟩

-- REPORTS
end SK
end
end
#check SK.original_attached_midpoint
#print axioms SK.original_attached_midpoint
#check SK.original_sampled_caps
#print axioms SK.original_sampled_caps
#check SK.retained_top_midpoint
#print axioms SK.retained_top_midpoint
