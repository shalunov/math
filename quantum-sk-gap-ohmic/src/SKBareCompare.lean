module
public import SKLogBudget

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι κ : Type} [MeasurableSpace P] [Fintype ι] [Fintype κ]
variable {μ : Measure P} [IsProbabilityMeasure μ]
variable {b d : P → ℝ} {F : ι → P → ℝ} {G : κ → P → ℝ} {C : ℝ}

theorem wick_lip (u : Tame b) (v : Tame d) (k : ∀ i, Tame (F i)) (h : ∀ p, |b p-d p| ≤ C) :
    |wickValue μ b F - wickValue μ d F| ≤ C := by
  unfold wickValue gValue
  rw [← integral_sub (g_log_int u k _ _) (g_log_int v k _ _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=C) ?_).trans_eq (by simp)
  filter_upwards with g
  rw [Real.norm_eq_abs]
  exact log_expo_lip (score_tame u k _ _ _) (score_tame v k _ _ _) (fun p => by
    simp only [gScore,add_sub_add_right_eq_sub];exact h p)

theorem bare_side (k : ∀ i, Tame (F i)) (l : ∀ i, Tame (G i))
    (c : 0 ≤ C) (r : ∀ p q, |(∑ i, F i p * F i q) - (∑ i, G i p * G i q)| ≤ C) :
    gValue μ (fun _ => 0) F 1 0 - gValue μ (fun _ => 0) G 1 0 ≤ C := by
  rw [bare_wick,bare_wick]
  have t := wick_budget (μ:=μ) (half_tame k) k l c
    (fun p q => by linarith [(abs_le.mp (r p q)).1])
  have e := wick_lip (μ:=μ) (half_tame k) (half_tame l) l (C:=C/2)
    (fun p => by unfold selfHalf; rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
                 exact div_le_div_of_nonneg_right (r p p) (by norm_num))
  linarith [(abs_le.mp e).2]

theorem bare_compare (k : ∀ i, Tame (F i)) (l : ∀ i, Tame (G i))
    (c : 0 ≤ C) (r : ∀ p q, |(∑ i, F i p * F i q) - (∑ i, G i p * G i q)| ≤ C) :
    |gValue μ (fun _ => 0) F 1 0 - gValue μ (fun _ => 0) G 1 0| ≤ C :=
  abs_sub_le_iff.mpr ⟨bare_side k l c r,bare_side l k c fun p q => by
    rw [abs_sub_comm];exact r p q⟩

-- REPORTS
end SK
end
end
#check SK.wick_lip
#print axioms SK.wick_lip
#check SK.bare_side
#print axioms SK.bare_side
#check SK.bare_compare
#print axioms SK.bare_compare
