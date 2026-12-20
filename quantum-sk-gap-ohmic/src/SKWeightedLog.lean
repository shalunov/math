module
public import SKWeightedVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}

variable {R : ι → ℝ}

theorem score_ltwo (h : Tame b) (l : ∀ i, Tame (F i)) (c : ι → ℝ) :
    MemLp (gLog μ b F 1 c) 2 (white ι) := by
  obtain ⟨L,q⟩ := h.2
  choose D r using fun i => (l i).2
  have v : MemLp (gCost D 1 c) 2 (white ι) :=
    memLp_finsetSum _ fun i _ =>
      ((((wcltwo i).abs.const_mul (|(1 : ι → ℝ) i|)).mul_const (D i)).add (memLp_const _))
  refine ((memLp_const L).add v).mono' (g_z_m μ h l 1 c).log.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs]
  apply log_expo_bound (score_tame h l 1 c g)
  exact fun p => (abs_add_le ..).trans (add_le_add (q p)
    (g_cost_cap r (a:=1) (c:=c) (fun _ => le_rfl) (fun _ => le_rfl) g p))

theorem loaded_edges (h : Tame b) (l : ∀ i, Tame (F i)) (c : ι → ℝ)
    (r : ∀ i p, |F i p| ≤ R i) : wcEdgeBound (gLog μ b F 1 c) R := by
  intro x y e he
  apply log_expo_lip (score_tame h l _ _ _) (score_tame h l _ _ _)
  intro p
  simp only [gScore,Pi.one_apply,one_mul,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    add_sub_add_right_eq_sub,← sub_mul]
  rw [Finset.sum_eq_single e]
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (r e p) (abs_nonneg _)
  · intro i _ a
    simp [he i a]
  simp

theorem loaded_variance (h : Tame b) (l : ∀ i, Tame (F i)) (c : ι → ℝ)
    (r : ∀ i p, |F i p| ≤ R i) :
    (∫ g, (gLog μ b F 1 c g - gValue μ b F 1 c)^2 ∂white ι) ≤ 2 * ∑ i, R i^2 := by
  rw [Finset.mul_sum]
  exact wcindependent_variance (score_ltwo h l c) (loaded_edges h l c r)

-- REPORTS
end SK
end
end
#check SK.score_ltwo
#print axioms SK.score_ltwo
#check SK.loaded_edges
#print axioms SK.loaded_edges
#check SK.loaded_variance
#print axioms SK.loaded_variance
