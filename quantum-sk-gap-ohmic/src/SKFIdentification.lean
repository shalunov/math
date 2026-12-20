module
public import SKFGap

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
variable [IsProbabilityMeasure α] {hg : 0 ≤ Γ} {η : ℝ → ProbabilityMeasure ℝ}

theorem actual_heat_flow (a : actualForward hg hb X α η) (p : AdmissibleTop hb D α z) :
    HeatFlow Γ β X α z.val (backwardHeat Γ β X α) η :=
  ⟨forward_initial a,backward_unbiased hg hb X _ _,backward_tail hg hb p X,
    fun t _ => backward_curvature hg hb X _ t,(identified_continuity a).1,
    (identified_continuity a).2,fun _ => actual_bracket a,
    fun _ h o => backward_gap hg hb p X h.2 o,fun _ h o _ => forward_gap a p h o⟩

theorem exact_next11 : ∀ {Γ β γ : ℝ} (_hg : 0 ≤ Γ) (hb : 0 < β),
  γ ∈ Set.Ioo (1/4:ℝ) (1/2) →
  ∀ D ∈ optimizerSet β (physicalF Γ β) 0,
  let X := shiftedMark (β^2/4) 0 D
  ∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
    AdmissibleTop hb D (overlapMarginal ρ) z → 0 < z.val →
    let α := overlapMarginal ρ
    let g := backwardHeat Γ β X α
    ∀ S : ℝ → ℝ, Continuous S → (∀ t, S t ∈ Set.Icc (0:ℝ) 1) → S 0 = 0 →
      (∀ t ∈ Set.Ico (0:ℝ) 1, Tendsto (fun k => meshWeight Γ β X α k (clockIndex k t))
        atTop (𝓝 (S t))) →
      (∀ t ∈ lawSupport α, IsMinOn (scalarPotential S) (Set.Icc (0:ℝ) 1) t) →
      (∀ t ∈ lawSupport α, S t = t) →
    ∃ η : ℝ → ProbabilityMeasure ℝ,
      (η 0).toMeasure = Measure.dirac 0 ∧
      Continuous (momentAt g η) ∧ Continuous (clockRate β g η) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, momentAt g η t = ∫ x in (0:ℝ)..t, clockRate β g η x) ∧
      (∀ r ∈ Set.Ico 0 z.val, (∀ y ∈ Set.Ioo r z.val, y ∉ lawSupport α) →
        ∀ f : ℝ → ℝ, Continuous f → (∀ y, |f y| ≤ 1) →
          (∫ y, f y ∂(η z.val).toMeasure) =
          ∫ x, ∫ y, f y ∂gapKernel Γ β X r z.val (lawMass α r) x ∂(η r).toMeasure) ∧
      Set.EqOn (momentAt g η) S (Set.Icc (0:ℝ) 1) := by
  intro Γ β γ hg hb _ D _ X N v ρ z _ a _ α g S c _ _ l _ _
  obtain ⟨η,w⟩ := construct_forward hg hb X α
  have j := actual_heat_flow w a
  exact ⟨η,j.initial,j.regular,j.rate,j.bracket,j.forward,identified_clock w c l⟩

-- REPORTS
end SK
end
end
#check SK.actual_heat_flow
#print axioms SK.actual_heat_flow
#check SK.exact_next11
#print axioms SK.exact_next11
