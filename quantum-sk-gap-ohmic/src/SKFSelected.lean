module
public import SKFContact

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
variable {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem selected_forward (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z) :
    let X := shiftedMark (β^2/4) 0 D
    let α := overlapMarginal ρ
    let g := backwardHeat Γ β X α
    ∃ η, actualForward hg hb X α η ∧ HeatFlow Γ β X α z.val g η ∧
      TransportVariation Γ β X α (momentAt g η) ∧
      (∀ t ∈ lawSupport α, IsMinOn (scalarPotential (momentAt g η)) (Set.Icc (0:ℝ) 1) t) ∧
      (∀ t ∈ lawSupport α, t < 1 ∧ momentAt g η t = t) ∧
      z.val = (∫ y, (printedTerminalMean Γ β X z.val y)^2 ∂(η z.val).toMeasure) ∧
      β^2 * (∫ y, (deriv (printedTerminalMean Γ β X z.val) y)^2 ∂(η z.val).toMeasure) ≤ 1 ∧
      ∀ r, 0 ≤ r → r < z.val →
        (r ∈ lawSupport α ∨ (r=0 ∧ lawSupport α ∩ Set.Iio z.val = ∅)) →
        (∀ y ∈ Set.Ioo r z.val, y ∉ lawSupport α) →
        Nonempty (OriginalLastGapData Γ β X (momentAt g η) (lawSupport α) r z.val) := by
  intro X α g
  obtain ⟨η,a⟩ := construct_forward hg hb X α
  have h := actual_heat_flow a p
  have l := (selected_minimum hg hb e d s).1.le
  have c := forward_minimizer a p l
  have j := moment_contact hg hb p h c
  exact ⟨η,a,h,forward_transport a,c,j,((j _ (support_top p)).2.symm.trans
    (moment_terminal hg hb h ⟨le_rfl,z.property.2⟩)),forward_stability a p l,
    selected_last_gap hg hb p h c⟩

theorem actual_small_beta_row (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (b : β < 1) :
    matchedRowTest Γ β γ D ∧
    ∀ N v ρ, SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ →
      ∀ u : ℝ, 0 < u → Tendsto (fun i => (powerLaw (N i)).real
        (excludedDraws Γ β γ (shiftedMark (β^2/4) 0 D) (N i) u (v i))) atTop (𝓝 0) := by
  refine ⟨matched_from_identification hg hb e d (exact_next11 hg hb e D d)
    (fun _ _ _ _ _ _ _ => .inr (.inl b)),?_⟩
  intro N v ρ s
  obtain ⟨z,p⟩ := hierarchy_endpoint hg hb e.2 d s
  obtain ⟨_,_,H,_,c,_⟩ := selected_forward hg hb e.2 d s p
  exact (top_row_limit hg hb e.2 d s p (selected_small_beta_top hg hb p H c b)).2

-- REPORTS
end SK
end
end
#check SK.selected_forward
#print axioms SK.selected_forward
#check SK.actual_small_beta_row
#print axioms SK.actual_small_beta_row
