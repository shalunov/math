module
public import SKTSupportMinimum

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

theorem matched_from_identification (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    let X := shiftedMark (β^2/4) 0 D
  (  ∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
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
      Set.EqOn (momentAt g η) S (Set.Icc (0:ℝ) 1)) →
  (  ∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
    AdmissibleTop hb D (overlapMarginal ρ) z → 0 < z.val →
    CurrentComparison Γ β X z.val ∨ β < 1 ∨
      ∃ U : ℝ, 0 ≤ U ∧ U < 1 ∧ ∀ y, β * deriv (printedTerminalMean Γ β X z.val) y ≤ U) →
  matchedRowTest Γ β γ D := by
  intro X f j
  apply matched_from_forward hg hb e d _ j
  intro N v ρ z s a hz
  obtain ⟨S,c,b,h,l,_,m,w⟩ := selected_clock_contact hg hb e.2 d s a
  obtain ⟨η,i,t,r,y,g,o⟩ := f N v ρ z s a hz S c b h l m w
  refine ⟨η,id,i,t,r,y,g,tendsto_id,clock_ae ?_⟩
  intro u hu
  rw [o (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu.1,hu.2.le⟩)]
  exact l u hu

-- REPORTS
end SK
end
end
#check SK.matched_from_identification
#print axioms SK.matched_from_identification
