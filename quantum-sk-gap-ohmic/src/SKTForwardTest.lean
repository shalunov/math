module
public import SKTClockIntegral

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

theorem transport_from_carried [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    {S : ℝ → ℝ} {φ : ℕ → ℕ} (p : Tendsto φ atTop atTop)
    (l : ∀ᵐ t ∂clock, Tendsto (fun n => meshWeight Γ β X α (φ n) (clockIndex (φ n) t))
      atTop (𝓝 (S t))) :
    TransportVariation Γ β X α S := by
  intro u _
  refine ⟨priceLine Γ β X α u,fun _ h => mesh_line_limit hg hb X u h,?_⟩
  have h := continuum_first_variation (α:=α) hg hb X u
  rw [price_clock_pair hg hb X p l] at h
  exact h

theorem matched_from_forward (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    let X := shiftedMark (β^2/4) 0 D
  (  ∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
    AdmissibleTop hb D (overlapMarginal ρ) z → 0 < z.val →
    let α := overlapMarginal ρ
    let g := backwardHeat Γ β X α
    ∃ (η : ℝ → ProbabilityMeasure ℝ) (φ : ℕ → ℕ),
      (η 0).toMeasure = Measure.dirac 0 ∧
      Continuous (momentAt g η) ∧ Continuous (clockRate β g η) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, momentAt g η t = ∫ x in (0:ℝ)..t, clockRate β g η x) ∧
      (∀ r ∈ Set.Ico 0 z.val, (∀ y ∈ Set.Ioo r z.val, y ∉ lawSupport α) →
        ∀ f : ℝ → ℝ, Continuous f → (∀ y, |f y| ≤ 1) →
          (∫ y, f y ∂(η z.val).toMeasure) =
          ∫ x, ∫ y, f y ∂gapKernel Γ β X r z.val (lawMass α r) x ∂(η r).toMeasure) ∧
      Tendsto φ atTop atTop ∧
      (∀ᵐ t ∂clock, Tendsto (fun n => meshWeight Γ β X α (φ n) (clockIndex (φ n) t))
        atTop (𝓝 (momentAt g η t)))) →
  (  ∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
    AdmissibleTop hb D (overlapMarginal ρ) z → 0 < z.val →
    CurrentComparison Γ β X z.val ∨ β < 1 ∨
      ∃ U : ℝ, 0 ≤ U ∧ U < 1 ∧ ∀ y, β * deriv (printedTerminalMean Γ β X z.val) y ≤ U) →
  matchedRowTest Γ β γ D := by
  intro X f j
  obtain ⟨N,v,ρ,s⟩ := selected_array hg hb e d
  obtain ⟨z,a⟩ := hierarchy_endpoint hg hb e.2 d s
  refine (selected_price_test hg hb e.2 d s a ?_).1
  intro hz
  obtain ⟨η,φ,i,m,r,b,y,p,l⟩ := f N v ρ z s a hz
  refine ⟨fun u _ t ht => actual_point_trial hg hb X u ht,
    backwardHeat Γ β X (overlapMarginal ρ),η,?_,transport_from_carried hg hb X p l,
    j N v ρ z s a hz⟩
  exact ⟨i,backward_unbiased hg hb X _ _,backward_tail hg hb a X,
    fun t _ => backward_curvature hg hb X _ t,m,r,b,
    fun _ ht o => backward_gap hg hb a X ht.2 o,y⟩

-- REPORTS
end SK
end
end
#check SK.transport_from_carried
#print axioms SK.transport_from_carried
#check SK.matched_from_forward
#print axioms SK.matched_from_forward
