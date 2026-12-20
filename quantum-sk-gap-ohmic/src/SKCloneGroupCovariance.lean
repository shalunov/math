module
public import SKCloneOriginalConditionalEvent
public import SKAction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators RealInnerProductSpace
namespace SK

variable {n : ℕ} {R : Type*} [Fintype R]

def cloneGroupAction (β : ℝ) (g : Sample n) (x : R→History n) : ℝ := ∑ a,Gaction β g (x a)

def cloneGroupXi (β : ℝ) (D : R×R→Kern) : ℝ := (β^2/2)*∑ ab,‖D ab‖^2

def cloneCrossBlocks (β : ℝ) (x y : R→History n) : R×R→Kern :=
  fun ab=>Rblock β (x ab.1) (y ab.2)

theorem clone_group_linear_coeff (β : ℝ) (x : R→History n) (g : Sample n) :
    cloneGroupAction β g x = linear (fun e=>∑ a,clockCoeff β (x a) e) g := by
  simp only [cloneGroupAction,linear,Gaction, Finset.sum_mul]
  exact Finset.sum_comm

/-- The genuine disorder contribution of all ordered pairs of
    clone blocks. No symmetry of the cross-overlap is invoked. -/
theorem clone_group_cov_original (hn : 0<n) (β : ℝ) (x y : R→History n) :
    (∫ g,cloneGroupAction β g x*cloneGroupAction β g y ∂disorder n) =
      (n:ℝ)*cloneGroupXi β (cloneCrossBlocks β x y) := by
  simp_rw [clone_group_linear_coeff]
  rw [linear_cov]
  unfold cloneGroupXi cloneCrossBlocks
  calc
    _ = ∑ a,∑ b,∑ e,clockCoeff β (x a) e * clockCoeff β (y b) e := by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _=>Finset.sum_comm
    _ = _ := by
      simp_rw [clockCoeff_product hn]
      rw [← mul_assoc,Finset.mul_sum,Fintype.sum_prod_type]

/-- The exact compensation covariance discrepancy in R102
    (lines 893–903), using the actual common-disorder original
    batch. The array D need not be a symmetric function on the
    two ordered clone labels. -/
theorem clone_group_covariance_completed (hn : 0<n) (β : ℝ)
    (x y : R→History n) (D : R×R→Kern) :
    (∫ g,cloneGroupAction β g x*cloneGroupAction β g y ∂disorder n)/(n:ℝ) +
      cloneGroupXi β D - β^2 * (∑ ab,inner ℝ (D ab) (cloneCrossBlocks β x y ab)) =
        cloneGroupXi β (cloneCrossBlocks β x y-D) := by
  rw [clone_group_cov_original hn β x y,mul_comm (n:ℝ),mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr hn.ne')]
  unfold cloneGroupXi
  calc
    _ = (β^2/2)*∑ ab, (‖cloneCrossBlocks β x y ab‖^2+‖D ab‖^2 -
      2*inner ℝ (D ab) (cloneCrossBlocks β x y ab)) := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro ab _
      rw [Pi.sub_apply,norm_sub_sq_real,
        real_inner_comm (D ab) (cloneCrossBlocks β x y ab)]
      ring

theorem clone_group_self_cap (β ε : ℝ) (hε : 0≤ε) (D : R×R→Kern)
    (x : R→History n) (hD : ∀ ab,‖cloneCrossBlocks β x x ab-D ab‖≤ε) :
    cloneGroupXi β (cloneCrossBlocks β x x-D)/2 ≤
      β^2*(Fintype.card R:ℝ)^2*ε^2/4 := by
  unfold cloneGroupXi
  have hsum : (∑ ab,‖(cloneCrossBlocks β x x-D) ab‖^2)≤
      ∑ _ : R×R,ε^2 := by
    apply Finset.sum_le_sum
    intro ab _
    exact (sq_le_sq₀ (norm_nonneg _) hε).mpr (hD ab)
  have hh := mul_le_mul_of_nonneg_left hsum (show 0≤β^2/2 by positivity)
  refine (div_le_div_of_nonneg_right hh (by norm_num)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Nat.cast_mul]
  ring

theorem clone_group_two_sample_nonnegative (β : ℝ) (x y : R→History n) (D : R×R→Kern) :
    0≤cloneGroupXi β (cloneCrossBlocks β x y-D) := by unfold cloneGroupXi; positivity

end SK
end
end
#print axioms SK.clone_group_cov_original
#print axioms SK.clone_group_covariance_completed
#print axioms SK.clone_group_self_cap
