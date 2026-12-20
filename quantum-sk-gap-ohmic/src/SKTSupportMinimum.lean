module
public import SKTClockUnique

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
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem selected_clock_contact (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) :
    let X := shiftedMark (β^2/4) 0 D
    let α := overlapMarginal ρ
    ∃ S : ℝ → ℝ, Continuous S ∧ (∀ t, S t ∈ Set.Icc (0:ℝ) 1) ∧ S 0 = 0 ∧
      (∀ t ∈ Set.Ico (0:ℝ) 1, Tendsto (fun k => meshWeight Γ β X α k (clockIndex k t))
        atTop (𝓝 (S t))) ∧
      TransportVariation Γ β X α S ∧
      (∀ t ∈ lawSupport α, IsMinOn (scalarPotential S) (Set.Icc (0:ℝ) 1) t) ∧
      (∀ t ∈ lawSupport α, S t = t) := by
  intro X α
  have i : ∀ᵐ y ∂α, 0 ≤ y.val := by
    filter_upwards [Measure.support_mem_ae] with y h
    exact (a.2.1 y h).1
  obtain ⟨S,c,b,h,l⟩ := clock_exists hg hb X i
  have v := transport_from_carried hg hb X tendsto_id (clock_ae (φ:=id) l)
  obtain ⟨_,_,w,f⟩ := actual_increment_limit hg hb e d s
  have j := trial_point_contact hg hb s a w f
    (fun u _ _ ht => actual_point_trial hg hb _ u ht) c v
  refine ⟨S,c,b,h,l,v,j,fun t ht => ?_⟩
  have y := support_unit a ht
  rcases y.1.eq_or_lt with rfl|h0
  · exact h
  rcases y.2.eq_or_lt with rfl|h1
  · have r : (0:ℝ)-1 ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 1 :=
      sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc zero_le_one])
    have u := (j 1 ht).localize.hasFDerivWithinAt_nonneg
      (potential_deriv c 1).hasDerivWithinAt.hasFDerivWithinAt r
    change 0 ≤ ((0:ℝ)-1)*(1-S 1) at u
    linarith [(b 1).2]
  exact (sub_eq_zero.mp (((j t ht).isLocalMin (Icc_mem_nhds h0 h1)).hasDerivAt_eq_zero
    (potential_deriv c t))).symm

-- REPORTS
end SK
end
end
#check SK.selected_clock_contact
#print axioms SK.selected_clock_contact
