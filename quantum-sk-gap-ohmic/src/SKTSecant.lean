module
public import SKTRebase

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


theorem mesh_half_lip [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (k : ℕ) (a : 0 ≤ t) (j : t ≤ p) (b : p ≤ 1/2) :
    |meshLine Γ β X α u k p - meshLine Γ β X α u k t| ≤ 2*cellBudget β * |p-t| := by
  have h : t ∈ Set.Ico (0:ℝ) 1 := ⟨a,by linarith⟩
  have v : p ∈ Set.Icc t 1 := ⟨j,by linarith⟩
  have := move_prob (α:=α) u ⟨h.1,h.2.le⟩
  have w := segment_parameter h.2 v
  have e := mesh_change (α:=pointMove α u t) hg hb X u k w
  rw [move_rebase α u h v] at e
  apply e.trans
  apply (mul_le_mul_of_nonneg_right (mesh_budget_uniform β k) w.1).trans
  rw [abs_of_nonneg (sub_nonneg.mpr j),mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (cell_budget_nonneg _)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr j) (by linarith : 0 ≤ 1-2*t)]

theorem mesh_cont [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (k : ℕ) (a : t ≤ 1/2) :
    ContinuousOn (meshLine Γ β X α u k) (Set.Icc 0 t) := by
  apply LipschitzOnWith.continuousOn (K:=NNReal.mk (2*cellBudget β)
    (mul_nonneg (by norm_num) (cell_budget_nonneg _)))
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with e|e
  · rw [abs_sub_comm,abs_sub_comm x]
    exact mesh_half_lip hg hb X u _ hx.1 e (hy.2.trans a)
  exact mesh_half_lip hg hb X u _ hy.1 e (hx.2.trans a)

theorem rate_compare [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (k : ℕ) (a : 0 < t) (b : t ≤ 1/2)
    (j : ∀ x ∈ Set.Ico 0 t, |lineRate Γ β X α u k x - d| ≤ C) :
    |(meshLine Γ β X α u k t - meshLine Γ β X α u k 0)/t - d| ≤ C := by
  let f := meshLine Γ β X α u k
  have m := (mesh_cont (α:=α) hg hb X u k b).sub
    (show ContinuousOn (fun y : ℝ => d*y) (Set.Icc 0 t) by fun_prop)
  have e := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f:=fun x => f x - d*x) (f':=fun x => lineRate Γ β X α u k x-d) (C:=C)
    m (fun x hx => by
      have h := mesh_right (α:=α) hg hb X u k (t:=x) ⟨hx.1,lt_trans hx.2 (by linarith)⟩
      simpa only [mul_one] using! h.sub (((hasDerivAt_id' x).const_mul d).hasDerivWithinAt))
      (fun x hx => by rw [Real.norm_eq_abs]; exact j x hx) t ⟨a.le,le_rfl⟩
  rw [Real.norm_eq_abs,mul_zero,sub_zero,sub_zero] at e
  rw [show (meshLine Γ β X α u k t - meshLine Γ β X α u k 0)/t - d =
    (f t - d*t - f 0)/t by unfold f;field_simp;ring,
    abs_div,abs_of_pos a,div_le_iff₀ a]
  exact e

-- REPORTS
end SK
end
end
#check SK.mesh_half_lip
#print axioms SK.mesh_half_lip
#check SK.mesh_cont
#print axioms SK.mesh_cont
#check SK.rate_compare
#print axioms SK.rate_compare
