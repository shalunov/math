module
public import SKRSpinLaw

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
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def touchedForward (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) (w : GridSpace β)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band) (η : ℝ → ProbabilityMeasure ℝ) :=
  let X := shiftedMark (β^2/4) 0 D
  let g := backwardHeat Γ β X α
  actualForward hg hb X α η ∧ HeatFlow Γ β X α z.val g η ∧
  TransportVariation Γ β X α (momentAt g η) ∧
  (∀ t ∈ lawSupport α, IsMinOn (scalarPotential (momentAt g η)) (Set.Icc (0:ℝ) 1) t) ∧
  (∀ t ∈ lawSupport α, t < 1 ∧ momentAt g η t = t) ∧
  z.val = (∫ y, (printedTerminalMean Γ β X z.val y)^2 ∂(η z.val).toMeasure) ∧
  β^2 * (∫ y, (deriv (printedTerminalMean Γ β X z.val) y)^2 ∂(η z.val).toMeasure) ≤ 1 ∧
  (∀ s ∈ Set.Icc 0 β, ∀ t ∈ Set.Icc 0 β, profile Γ hb w |s-t| - z.val =
    ∫ y, spinConnected (thermalTilt Γ hb D z.val y) s t ∂(η z.val).toMeasure) ∧
    ∀ r, 0 ≤ r → r < z.val →
      (r ∈ lawSupport α ∨ (r=0 ∧ lawSupport α ∩ Set.Iio z.val = ∅)) →
      (∀ y ∈ Set.Ioo r z.val, y ∉ lawSupport α) →
      Nonempty (OriginalLastGapData Γ β X (momentAt g η) (lawSupport α) r z.val)

def testedSelection (hg : 0 ≤ Γ) (hb : 0 < β) (N : ℕ → ℕ) (x : CloneRetained) (j : ℕ)
    (w : GridSpace β) (γ : ℝ) :=
  let D := x.1 (j,j)
  let X := shiftedMark (β^2/4) 0 D
  ∃ M u π z η, SelectedArray Γ β γ X M u π ∧
    (∀ m, Hierarchy (overlapMarginal π) m (jointOverlaps π m)) ∧
    AdmissibleTop hb D (overlapMarginal π) z ∧
    continuumPrice Γ β X (overlapMarginal π) = physicalF Γ β X ∧
    touchedForward hg hb D w (overlapMarginal π) z η ∧
    physicalComparisons Γ hb N x j z.val

theorem tested_selection (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (b : retainedMark Γ hb (x.1 (j,j)) w) {γ : ℝ} (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) :
    testedSelection hg hb N x j w γ := by
  have d := b.2.2.1
  obtain ⟨M,u,π,s⟩ := selected_array hg hb e d
  obtain ⟨z,p⟩ := hierarchy_endpoint hg hb e.2 d s
  have m := (selected_minimum hg hb e.2 d s).1
  obtain ⟨η,f,H,v,c,t,r,k,l⟩ := selected_forward hg hb e.2 d s p
  exact ⟨M,u,π,z,η,s,selected_hierarchy hg hb s,p,m,⟨f,H,v,c,t,r,k,
    fun _ g _ y => thermal_connected hg b p m f g y,l⟩,physical_comparisons h a p⟩

-- REPORTS
end SK
end
end
#check SK.tested_selection
#print axioms SK.tested_selection
