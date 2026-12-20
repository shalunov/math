module
public import SKFTwoTime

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


theorem unrestricted_row_false :
    ¬ (∀ {Γ β γ : ℝ}, 0 < Γ → 0 < β → γ ∈ Set.Ioo (1/4:ℝ) (1/2) →
       ∀ D ∈ optimizerSet β (physicalF Γ β) 0, matchedRowTest Γ β γ D) := by
  intro h
  obtain ⟨g,D,d,n⟩ := positive_field_counterexample
  exact n (h g (by norm_num) (by constructor <;> norm_num) D d)

theorem sampled_unit_temperature {hg : 0 ≤ Γ} {ν : ProbabilityMeasure (GridSpace β)}
    (l : GridLimit hg hb ν) (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (b : β ≤ 1) :
    ∀ᵐ w₀ ∂ν.toMeasure, GridGood Γ hb w₀ ∧
      (∃! τ, FoldedLaw β (profile Γ hb w₀) τ) ∧
      ∃ D ∈ optimizerSet β (physicalF Γ β) 0, unitProfile Γ hb w₀ =ᵐ[clock2] D ∧
        matchedRowTest Γ β γ D ∧ ringState Γ β 1 D ∧
        ∀ N v ρ z, SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ →
          AdmissibleTop hb D (overlapMarginal ρ) z →
          z.val = 0 ∧ (∀ t ∈ Set.Icc 0 β, 0 ≤ profile Γ hb w₀ t - z.val) ∧
          (∫ t in (0:ℝ)..β, profile Γ hb w₀ t - z.val) ∈ Set.Ioc (0:ℝ) 1 := by
  filter_upwards [sampled_optimizer l] with w h
  obtain ⟨j,f,D,d,m⟩ := h
  obtain ⟨r,a,_⟩ := matched_unit_temperature hg hb e d b
  refine ⟨j,f,D,d,m,r,a,?_⟩
  intro N v ρ z s p
  obtain ⟨_,_,_,_,_,_,_,t,_⟩ := sampled_susceptibility hg hb e.2 d j m s p
  have k := unit_temperature_zero hg hb e.2 d s p b
  refine ⟨k,?_,t⟩
  intro u hu
  obtain ⟨τ,g,_⟩ := f
  rw [k,sub_zero,g.value u hu]
  exact integral_nonneg (fun x => by unfold SK.thermal;positivity)

-- REPORTS
end SK
end
end
#check SK.unrestricted_row_false
#print axioms SK.unrestricted_row_false
#check SK.sampled_unit_temperature
#print axioms SK.sampled_unit_temperature
