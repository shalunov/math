module
public import SKTReadout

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


theorem abs_scaled_light (s : ℝ) : lightLog (gaussianReal 0 1) (fun z => |s*z|) := by
  simpa only [zero_add] using heat_light_one abs_control s 0

theorem cell_monotone (β : ℝ) (v : |d| ≤ 1) :
    cellBudget (d*β) ≤ d^2 * cellBudget β := by
  have h (z : ℝ) : |d*β*z| ≤ |β*z| := by
    rw [mul_assoc,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) v
  have a := abs_scaled_light (d*β)
  have b := abs_scaled_light β
  have i := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (light_interior b 1) 2
  unfold cellBudget cgfBudget
  rw [← mul_div_assoc,← integral_const_mul]
  refine div_le_div₀ (integral_nonneg fun _ => by positivity) (integral_mono
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (light_interior a 1) 2)
      (i.const_mul _) ?_) (integral_exp_pos (b.2 _)) (integral_mono (b.2 _) (a.2 _) ?_)
  · intro z
    dsimp only
    rw [mul_assoc d β,abs_mul d,mul_pow,sq_abs d,mul_assoc (d^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [one_mul,one_mul,Real.exp_le_exp,← abs_mul,← mul_assoc]
    exact h z
  intro z
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h z) (by norm_num))

theorem mesh_budget_uniform (β : ℝ) (k : ℕ) :
    (↑(k+1:ℕ):ℝ) * cellBudget (β/Real.sqrt ((k:ℝ)+1)) ≤ cellBudget β := by
  let x := (k:ℝ)+1
  have v : |(Real.sqrt x)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt x)⁻¹)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by unfold x; simp))
  push_cast
  rw [div_eq_inv_mul]
  refine (mul_le_mul_of_nonneg_left (cell_monotone β v) (by positivity : 0 ≤ (k:ℝ)+1)).trans_eq ?_
  change x * ((Real.sqrt x)⁻¹ ^ 2 * cellBudget β) = _
  rw [← mul_assoc,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity),one_mul]

theorem segment_estimate [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (a : t ∈ Set.Icc (0:ℝ) 1) :
    |continuumNum Γ β X (pointMove α u t) - continuumNum Γ β X α| ≤ cellBudget β * t := by
  have := move_prob (α:=α) u a
  exact le_of_tendsto ((numerator_continuum hg hb X (pointMove α u t)).sub
    (numerator_continuum hg hb X α)).abs (Eventually.of_forall fun k =>
      (mesh_change hg hb X u k a).trans (mul_le_mul_of_nonneg_right (mesh_budget_uniform β k) a.1))

-- REPORTS
end SK
end
end
#check SK.abs_scaled_light
#print axioms SK.abs_scaled_light
#check SK.cell_monotone
#print axioms SK.cell_monotone
#check SK.mesh_budget_uniform
#print axioms SK.mesh_budget_uniform
#check SK.segment_estimate
#print axioms SK.segment_estimate
