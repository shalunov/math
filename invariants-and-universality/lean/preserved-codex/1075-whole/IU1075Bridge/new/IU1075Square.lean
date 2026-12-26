import IU1075Checked
import IU1075Energy

/-! The coefficient identity is proved in the real matrix coefficients
of every complex unitary representation. The explicit flow permutes
only equal products. The Gram term then has the sign of a sum of squares. -/
namespace IU1075.Cert
noncomputable section
open Source Spectral
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : SL →* V ≃ₗᵢ[ℂ] V) (v : V)

theorem gram_inner :
    0 ≤ ∑ i : Index, ∑ j : Index,
      (gram i.val j.val : ℝ) * ⟪ρ (word i) v,ρ (word j) v⟫_ℝ := by
  simp only [gram_eq,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  rw [inner_square ρ v (fun i => (digit i.val k.val : ℝ))]
  exact sq_nonneg _

theorem gram_cost :
    ∑ i : Index, ∑ j : Index, (gram i.val j.val : ℝ) * C ρ v i j ≤ 0 := by
  rw [quadratic_cost ρ v _ row_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (gram_inner ρ v)

def flowTerm (i j : Index) : ℝ := (flow i.val j.val : ℝ) * C ρ v i j

theorem flow_cancel :
    ∑ i : Index, ∑ j : Index, flowTerm ρ v i j =
    ∑ i : Index, ∑ j : Index, flowTerm ρ v (perm (i,j)).1 (perm (i,j)).2 := by
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact (Equiv.sum_comp perm (fun u => flowTerm ρ v u.1 u.2)).symm

theorem identity (i j : Index) :
    (residual i.val j.val : ℝ) * C ρ v i j =
      1000000000000 * (d i * d j * C ρ v i j) -
        (if i = 0 then 270000000000 * (d j * C ρ v i j) else 0) -
        (gram i.val j.val : ℝ) * C ρ v i j +
        flowTerm ρ v i j - flowTerm ρ v (perm (i,j)).1 (perm (i,j)).2 := by
  have e : C ρ v (perm (i,j)).1 (perm (i,j)).2 = C ρ v i j :=
    congrArg (cost ρ v) (word_perm i j).symm
  have a : (perm (i,j)).1.val = posN i.val j.val / 121 := rfl
  have b : (perm (i,j)).2.val = posN i.val j.val % 121 := rfl
  simp only [flowTerm,e,a,b,residual,d,Fin.val_eq_zero_iff]
  split <;> push_cast <;> ring

theorem residual_sum :
    ∑ i : Index, ∑ j : Index, (residual i.val j.val : ℝ) * C ρ v i j =
      -2000000000000 * ‖lap ρ v‖^2 + 540000000000 * ⟪lap ρ v,v⟫_ℝ -
        ∑ i : Index, ∑ j : Index, (gram i.val j.val : ℝ) * C ρ v i j := by
  simp only [identity,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [flow_cancel,add_sub_cancel_right,lap_cost,Finset.sum_ite_eq']
  simp only [Finset.mem_univ,ite_true,linear_cost]
  ring

theorem residual_le (i j : Index) :
    (residual i.val j.val : ℝ) * C ρ v i j ≤
      (excess i.val j.val : ℝ) * (16 * ⟪lap ρ v,v⟫_ℝ) := by
  unfold excess
  split
  · rename_i h
    have hi : i = 0 := Fin.ext h.1
    have hj : j = 0 := Fin.ext h.2
    rw [hi,hj,C_zero,mul_zero,Int.cast_zero,zero_mul]
  have hn : 0 ≤ C ρ v i j := sq_nonneg _
  rw [Int.cast_max,Int.cast_zero]
  exact mul_le_mul (le_max_left _ _) (C_le ρ v i j) hn (le_max_right _ _)

theorem square_gap : SquareGap := by
  intro W _ _ _ σ x
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => residual_le σ x i j))
  simp only [←Finset.sum_mul,total] at h
  rw [residual_sum] at h
  linarith [gram_cost σ x,positive σ x]

theorem sl_kazhdan : IU1077.Kazhdan SL := kazhdan square_gap

end
end IU1075.Cert
