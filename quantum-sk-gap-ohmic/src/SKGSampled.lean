module
public import SKGMeanLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}

def continuationHit (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) (s : ℝ) (α : Measure ↥Band) [IsProbabilityMeasure α] :=
  let X := (β^2/2) • D
  ∃ (forward : ℝ → ProbabilityMeasure ℝ) (L : Kernel ℝ (History 1)),
    actualForward hg hb X α forward ∧ IsMarkovKernel L ∧
    cloneOriginalContinuationCertificate hg hb X α s L ∧
    ∀ᵐ u ∂(forward s).toMeasure, ∃ y,
      (thermalTilt Γ hb D s y).map (timeMean β 0) = (L u).map (timeMean β 0)

theorem sampled_continuation_hit (a : atLastSite hg hb M ν ρ η) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ w,
      physicalAt hg hb (fun n => M n + 1) ρ x j w ∧
      ∀ (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band),
      AdmissibleTop hb (x.1 (j,j)) α z →
      (let X := shiftedMark (β^2/4) 0 (x.1 (j,j))
       continuumPrice Γ β X α = physicalF Γ β X) →
      continuationHit hg hb (x.1 (j,j)) (cloneActualDualRadius hb x j) α := by
  filter_upwards [restored_mean_laws a,sampled_group_inputs a] with x h u
  intro j
  obtain ⟨w,hw,_⟩ := u j
  obtain ⟨_,r⟩ := h j
  refine ⟨w,hw,?_⟩
  intro α iα z e p
  obtain ⟨f,b⟩ := construct_forward hg hb ((β^2/2) • x.1 (j,j)) α
  obtain ⟨L,c,d,_,v⟩ := r α z e p f b
  exact ⟨f,L,b,c,d,v⟩

theorem grid_continuation_hit (h : GridLimit hg hb ν) :
    ∀ᵐ w ∂ν.toMeasure, ∀ D ∈ optimizerSet β (physicalF Γ β) 0,
    unitProfile Γ hb w =ᵐ[clock2] D →
    ∃ s ∈ Set.Icc 0 (profile Γ hb w (β/2)), positiveClock (D - s • probeMark hb 0) ∧
      HankelPositive β (fun t => cloneCanonicalLag Γ hb D t - s) ∧
      ∀ (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band),
      AdmissibleTop hb D α z →
      (let X := shiftedMark (β^2/4) 0 D
       continuumPrice Γ β X α = physicalF Γ β X) →
      continuationHit hg hb D s α := by
  obtain ⟨M,ρ,η,a,_⟩ := same_physical_attachment h
  filter_upwards [grid_with_common_fiber a.2.1 (sampled_continuation_hit a)] with w hw
  obtain ⟨x,b,_,g,r⟩ := hw
  obtain ⟨w',t,c⟩ := b 0
  intro D _ e
  have hd : D = x.1 (0,0) := Lp.ext (e.symm.trans g.2.2.2.1)
  subst D
  exact ⟨_,⟨t.2.2.1.1,r⟩,t.2.2.2.1,t.2.2.2.2.1,c⟩

-- REPORTS
end SK
end
end
#check SK.sampled_continuation_hit
#print axioms SK.sampled_continuation_hit
#check SK.grid_continuation_hit
#print axioms SK.grid_continuation_hit
