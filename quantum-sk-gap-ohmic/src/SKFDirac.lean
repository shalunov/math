module
public import SKFSelected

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


open ScalarCascade


theorem zero_admissible (hb : 0 < β) :
    AdmissibleTop hb 0 (Measure.dirac zeroEdge) zeroEdge := by
  refine ⟨?_,?_,?_⟩
  · have h : ∀ᵐ y ∂Measure.dirac zeroEdge, y ∈ (Measure.dirac zeroEdge).support :=
      Measure.support_mem_ae
    rwa [ae_dirac_eq] at h
  · intro y h
    have e : y = zeroEdge := Measure.support_subset_of_isClosed
      (isClosed_singleton (x:=zeroEdge)) (by simp [ae_dirac_eq]) h
    rw [e]
    exact ⟨le_rfl,le_rfl⟩
  · simp [zeroEdge,positiveClock]

theorem zero_continuum_price (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    continuumPrice Γ β X (Measure.dirac zeroEdge) = ringFree Γ β X := by
  rw [continuumPrice,integral_dirac,← backward_initial hb,
    backward_tail hg hb (zero_admissible hb) X 0 ⟨le_rfl,zero_le_one⟩,terminal_zero]
  simp [zeroEdge]

theorem zero_field_mean (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    printedTerminalMean Γ β X 0 0 = 0 := by
  have c := backward_unbiased hg hb X (Measure.dirac zeroEdge) 0
  rwa [backward_tail hg hb (zero_admissible hb) X 0 ⟨le_rfl,zero_le_one⟩,printed_response_eq hg hb] at c

theorem zero_slope_moment (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    deriv (printedTerminalMean Γ β X 0) 0 =
    expoE (freeLoops 1 Γ β) (localMark β X) (fun p => timeMean β 0 p ^ 2) := by
  have := free_prob hg hb 1
  obtain ⟨b,a⟩ := (local_tilt_tame β X 1).2
  have e := (terminal_mean_deriv (μ:=freeLoops 1 Γ β) (mean_tame β (0:Fin 1)).1
    (local_tilt_tame β X 1).1 (mean_abs _ _) a (β^2*0) 0).deriv
  have u := zero_field_mean hg hb X
  unfold printedTerminalMean at u ⊢
  rw [e,u]
  simp [terminalMoment,terminalMass,expoE,expoZ]

theorem necessary_stability (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (l : physicalF Γ β X = ringFree Γ β X) :
    β * expoE (freeLoops 1 Γ β) (localMark β X) (fun p => timeMean β 0 p ^ 2) ≤ 1 := by
  obtain ⟨η,a⟩ := construct_forward hg hb X (Measure.dirac zeroEdge)
  have h := forward_stability a (zero_admissible hb) ((zero_continuum_price hg hb X).trans l.symm).le
  change β^2 * (∫ x, (deriv (printedTerminalMean Γ β X 0) x)^2 ∂(η 0).toMeasure) ≤ 1 at h
  rw [forward_initial a,integral_dirac,zero_slope_moment hg hb,← mul_pow] at h
  exact le_of_sq_le_sq (h.trans_eq (one_pow 2).symm) zero_le_one
-- REPORTS
end SK
end
end
#check SK.zero_admissible
#print axioms SK.zero_admissible
#check SK.zero_continuum_price
#print axioms SK.zero_continuum_price
#check SK.zero_field_mean
#print axioms SK.zero_field_mean
#check SK.zero_slope_moment
#print axioms SK.zero_slope_moment
#check SK.necessary_stability
#print axioms SK.necessary_stability
