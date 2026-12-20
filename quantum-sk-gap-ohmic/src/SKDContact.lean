module
public import SKRAttachment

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

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}
theorem exact_mark (β : ℝ) (D : Kern) :
    shiftedMark (β^2/4) 0 D = (β^2/2) • D := by
  rw [shiftedMark,zero_add,show 2 * (β^2/4) = β^2/2 by ring]

theorem physical_envelope_reading (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : D ∈ optimizerSet β (physicalF Γ β) 0) :
    physicalF Γ β ((β^2/2) • D) - β^2/4 * ‖D‖^2 = envelope β (physicalF Γ β) 0 ∧
    Tendsto (fun n => physicalPressure n Γ β 0) atTop
      (𝓝 (physicalF Γ β ((β^2/2) • D) - β^2/4 * ‖D‖^2)) := by
  change contactValue β (physicalF Γ β) 0 D = _ at a
  rw [contactValue,exact_mark] at a
  exact ⟨a,a.symm ▸ marked_pressure_limit hg hb (physicalF_exact hg hb) 0⟩

theorem original_group_inputs (h : physicalAt hg hb N ρ x j w)
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    (e : AdmissibleTop hb (x.1 (j,j)) α z)
    (p : let X := shiftedMark (β^2/4) 0 (x.1 (j,j))
         continuumPrice Γ β X α = physicalF Γ β X) :
    let D := x.1 (j,j)
    let s := cloneActualDualRadius hb x j
    let X := (β^2/2) • D
    s ∈ Set.Icc 0 (profile Γ hb w (β/2)) ∧
    (∀ b ∈ α.support, b.val ∈ Set.Icc 0 z.val) ∧
    max s z.val ≤ 1 ∧ positiveClock (D - max s z.val • probeMark hb 0) ∧
    continuumPrice Γ β X α = physicalF Γ β X ∧
    physicalF Γ β X - β^2/4 * ‖D‖^2 = envelope β (physicalF Γ β) 0 ∧
    Tendsto (fun n => physicalPressure n Γ β 0) atTop
      (𝓝 (physicalF Γ β X - β^2/4 * ‖D‖^2)) := by
  obtain ⟨_,u,r,v,_⟩ := h
  have b := profile_bound hg u.1 (show β/2 ∈ Set.Icc 0 β from ⟨by positivity,by linarith⟩)
  dsimp only at p
  rw [exact_mark] at p
  refine ⟨r,e.2.1,max_le (r.2.trans b.2) z.property.2,?_,p,physical_envelope_reading hg hb u.2.2.1⟩
  rcases le_total (cloneActualDualRadius hb x j) z.val with k|k
  · rw [max_eq_right k]; exact e.2.2
  rw [max_eq_left k]; exact v

-- REPORTS
end SK
end
end
#check SK.exact_mark
#print axioms SK.exact_mark
#check SK.physical_envelope_reading
#print axioms SK.physical_envelope_reading
#check SK.original_group_inputs
#print axioms SK.original_group_inputs
