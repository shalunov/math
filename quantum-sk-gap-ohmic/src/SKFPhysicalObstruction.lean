module
public import SKFPhysicalSelection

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


theorem sampled_obstruction {hg : 0 ≤ Γ} {ν : ProbabilityMeasure (GridSpace β)}
    (l : GridLimit hg hb ν) (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (b : Γ*β ≤ Real.exp (-(β^2))) (a : 1 < β * (1 - Real.exp (β^2) * (Γ*β/3))) :
    ∀ᵐ w₀ ∂ν.toMeasure, GridGood Γ hb w₀ ∧ (∃! τ, FoldedLaw β (profile Γ hb w₀) τ) ∧
      ∃ D ∈ optimizerSet β (physicalF Γ β) 0, unitProfile Γ hb w₀ =ᵐ[clock2] D ∧
      ¬ matchedRowTest Γ β γ D ∧
      let X := shiftedMark (β^2/4) 0 D
      ∃ N v ρ z, SelectedArray Γ β γ X N v ρ ∧ AdmissibleTop hb D (overlapMarginal ρ) z ∧
        0 < z.val ∧ (∀ t ∈ Set.Icc 0 β, 0 < profile Γ hb w₀ t - z.val) ∧
        (∀ H ξ, spinExp β X z.val (β*H) ξ =
          H*(β * timeMean β 0 ξ) + β^2/2 * (∫ y,
            (profile Γ hb w₀ |β*y.1-β*y.2| - z.val) *
              (spin ξ 0 (β*y.1) * spin ξ 0 (β*y.2)) ∂clock2)) ∧
        (∫ t in (0:ℝ)..β, profile Γ hb w₀ t - z.val) ∈ Set.Ioc (0:ℝ) 1 ∧
        ¬ (CurrentComparison Γ β X z.val ∨ β < 1 ∨
          ∃ U : ℝ, 0 ≤ U ∧ U < 1 ∧ ∀ y, β * deriv (printedTerminalMean Γ β X z.val) y ≤ U) := by
  filter_upwards [sampled_optimizer l] with w h
  obtain ⟨j,f,D,d,m⟩ := h
  obtain ⟨N,v,ρ,s⟩ := selected_array hg hb e d
  obtain ⟨z,p⟩ := hierarchy_endpoint hg hb e.2 d s
  obtain ⟨u,r⟩ := unstable_selected_top hg hb e d a s p
  have k := physical_small_field_sign hg hb j b (top_barrier hg hb e.2 d s p).2
  obtain ⟨_,_,_,_,_,_,_,t,_⟩ := sampled_susceptibility hg hb e.2 d j m s p
  exact ⟨j,f,D,d,m,low_field_no_row hg hb e d a,N,v,ρ,z,s,p,u,k,
    residual_exponent hb m z.val,t,r⟩

theorem physical_row_counterexample :
    let Γ := Real.exp (-4) / 2
    let hg : 0 ≤ Γ := by unfold Γ; positivity
    let hb : (0:ℝ) < 2 := by norm_num
    ∃ ν : ProbabilityMeasure (GridSpace 2), GridLimit hg hb ν ∧
      ∀ᵐ w₀ ∂ν.toMeasure, GridGood Γ hb w₀ ∧ (∃! τ, FoldedLaw 2 (profile Γ hb w₀) τ) ∧
      ∃ D ∈ optimizerSet 2 (physicalF Γ 2) 0, unitProfile Γ hb w₀ =ᵐ[clock2] D ∧
        ¬ matchedRowTest Γ 2 (3/8) D ∧
        ∃ N v ρ z, SelectedArray Γ 2 (3/8) (shiftedMark (2^2/4) 0 D) N v ρ ∧
          AdmissibleTop hb D (overlapMarginal ρ) z ∧ 0 < z.val ∧
          (∀ t ∈ Set.Icc (0:ℝ) 2, 0 < profile Γ hb w₀ t - z.val) ∧
          (∫ t in (0:ℝ)..2, profile Γ hb w₀ t - z.val) ∈ Set.Ioc (0:ℝ) 1 := by
  intro Γ hg hb
  obtain ⟨ν,l,_⟩ := grid_compact hg hb id tendsto_id
  have e : (3/8:ℝ) ∈ Set.Ioo (1/4:ℝ) (1/2) := by constructor <;> norm_num
  have b : Γ*2 ≤ Real.exp (-((2:ℝ)^2)) := by unfold Γ;norm_num
  have a : 1 < (2:ℝ)*(1-Real.exp (2^2)*(Γ*2/3)) := by
    unfold Γ
    rw [show (2:ℝ)^2 = 4 by norm_num,Real.exp_neg]
    have p := Real.exp_pos 4
    field_simp
    norm_num
  refine ⟨ν,l,?_⟩
  filter_upwards [sampled_obstruction l e b a] with w h
  obtain ⟨j,f,D,d,m,r,N,v,ρ,z,s,p,u,k,_,t,_⟩ := h
  exact ⟨j,f,D,d,m,r,N,v,ρ,z,s,p,u,k,t⟩

theorem not_second_next11 : ¬ (∀ {Γ β γ : ℝ} (_hg : 0 ≤ Γ) (hb : 0 < β),
  γ ∈ Set.Ioo (1/4:ℝ) (1/2) →
  ∀ D ∈ optimizerSet β (physicalF Γ β) 0,
  let X := shiftedMark (β^2/4) 0 D
  ∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
    AdmissibleTop hb D (overlapMarginal ρ) z → 0 < z.val →
    CurrentComparison Γ β X z.val ∨ β < 1 ∨
      ∃ U : ℝ, 0 ≤ U ∧ U < 1 ∧ ∀ y, β * deriv (printedTerminalMean Γ β X z.val) y ≤ U) := by
  intro h
  obtain ⟨D,d,N,v,ρ,z,s,p,u,k⟩ := strict_query_counterexample
  exact k (h (by positivity) (by norm_num) (by constructor <;> norm_num) D d N v ρ z s p u)

-- REPORTS
end SK
end
end
#check SK.sampled_obstruction
#print axioms SK.sampled_obstruction
#check SK.physical_row_counterexample
#print axioms SK.physical_row_counterexample
#check SK.not_second_next11
#print axioms SK.not_second_next11
