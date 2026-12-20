module
public import SKFObstruction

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

theorem unstable_selected_top (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (v : 1 < β * (1 - Real.exp (β^2) * (Γ*β/3)))
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z) :
    let X := shiftedMark (β^2/4) 0 D
    0 < z.val ∧ ¬ (CurrentComparison Γ β X z.val ∨ β < 1 ∨
      ∃ U : ℝ, 0 ≤ U ∧ U < 1 ∧ ∀ y, β * deriv (printedTerminalMean Γ β X z.val) y ≤ U) := by
  intro X
  have j : 0 < z.val := lt_of_le_of_ne (p.2.1 z p.1).1 fun r =>
    low_field_no_row hg hb e d v (top_row_limit hg hb e.2 d s p r.symm).1
  obtain ⟨η,a,H,_,c,_⟩ := selected_forward hg hb e.2 d s p
  refine ⟨j,?_⟩
  rintro (t|t|⟨U,b,r,h⟩)
  · exact j.ne' (selected_current_zero hg hb p H c t)
  · exact j.ne' (selected_small_beta_top hg hb p H c t)
  exact j.ne' (selected_strict_zero hg hb p H c b r h)

theorem strict_query_counterexample :
    let Γ := Real.exp (-4) / 2
    let hb : (0:ℝ) < 2 := by norm_num
    ∃ D ∈ optimizerSet 2 (physicalF Γ 2) 0,
      let X := shiftedMark (2^2/4) 0 D
      ∃ N v ρ z, SelectedArray Γ 2 (3/8) X N v ρ ∧
        AdmissibleTop hb D (overlapMarginal ρ) z ∧ 0 < z.val ∧
        ¬ (CurrentComparison Γ 2 X z.val ∨ (2:ℝ) < 1 ∨
          ∃ U : ℝ, 0 ≤ U ∧ U < 1 ∧ ∀ y, 2 * deriv (printedTerminalMean Γ 2 X z.val) y ≤ U) := by
  intro Γ hb
  obtain ⟨g,D,d,_⟩ := positive_field_counterexample
  have e : (3/8:ℝ) ∈ Set.Ioo (1/4:ℝ) (1/2) := by constructor <;> norm_num
  obtain ⟨N,v,ρ,s⟩ := selected_array g.le hb e d
  obtain ⟨z,p⟩ := hierarchy_endpoint g.le hb e.2 d s
  refine ⟨D,d,N,v,ρ,z,s,p,unstable_selected_top g.le hb e d ?_ s p⟩
  unfold Γ
  rw [show (2:ℝ)^2 = 4 by norm_num,Real.exp_neg]
  have r := Real.exp_pos 4
  field_simp
  norm_num
-- REPORTS
end SK
end
end
#check SK.unstable_selected_top
#print axioms SK.unstable_selected_top
#check SK.strict_query_counterexample
#print axioms SK.strict_query_counterexample
