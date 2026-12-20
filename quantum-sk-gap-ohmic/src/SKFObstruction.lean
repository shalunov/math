module
public import SKFSmallField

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


theorem matched_necessary (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (m : matchedRowTest Γ β γ D) :
    β * (1 - Real.exp (β^2) * (Γ*β/3)) ≤ 1 := by
  obtain ⟨l,r⟩ := selected_state hg hb e d m
  have n := fixed_norm_le hg hb r.1
  let X := ringField β 1 D
  have b : ‖X‖ ≤ β^2/2 := by
    rw [show X = (β^2/2) • D by simp only [X,ringField,circleScale];congr 1;ring,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) n
  have := free_prob hg hb 1
  have u := expo_loss (μ:=freeLoops 1 Γ β) (local_tilt_tame β X 1)
    (tame_sq (mean_tame β (0:Fin 1))) (fun p => by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (mean_abs ..))
    (fun p => (single_mark_le β X p).trans b)
  rw [show 2 * (β^2/2) = β^2 by ring] at u
  have w := u.trans (mul_le_mul_of_nonneg_left (one_loop_variance hg hb) (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left (sub_le_comm.mp w) hb.le).trans (necessary_stability hg hb X l)

theorem low_field_no_row (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (v : 1 < β * (1 - Real.exp (β^2) * (Γ*β/3))) :
    ¬ matchedRowTest Γ β γ D := fun m => v.not_ge (matched_necessary hg hb e d m)

theorem positive_field_counterexample :
    let Γ := Real.exp (-4) / 2
    0 < Γ ∧ ∃ D ∈ optimizerSet 2 (physicalF Γ 2) 0,
      ¬ matchedRowTest Γ 2 (3/8) D := by
  intro Γ
  have hg : 0 < Γ := by unfold Γ; positivity
  have hb : (0:ℝ) < 2 := by norm_num
  obtain ⟨D,d⟩ := all_marks_attain hg.le hb (physicalF_exact hg.le hb) 0
  refine ⟨hg,D,d,low_field_no_row hg.le hb (by constructor <;> norm_num) d ?_⟩
  unfold Γ
  rw [show (2:ℝ)^2 = 4 by norm_num,Real.exp_neg]
  have p := Real.exp_pos 4
  field_simp
  norm_num

-- REPORTS
end SK
end
end
#check SK.matched_necessary
#print axioms SK.matched_necessary
#check SK.low_field_no_row
#print axioms SK.low_field_no_row
#check SK.positive_field_counterexample
#print axioms SK.positive_field_counterexample
