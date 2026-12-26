import IU1077Vertex
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace IU1077.Cap
noncomputable section
open Function

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (ρ : E →* V ≃ₗᵢ[ℝ] V)

theorem S_square (v : V) :
    ‖total ρ Swords v‖^2 =
    14 * ⟪total ρ Swords v,v⟫ + 3087 * ‖avg ρ Bwords v‖^2 := by
  have hs (v w : V) : ⟪total ρ Swords v,w⟫ = ⟪v,total ρ Swords w⟫ := by
    rw [S_line]
    exact flat_symm _ _ _ _ _ (fun i hi => cyc_symm ρ (line7 i hi) (by decide) _ _)
  have h := B_orth ρ v _ (B_fixed ρ v)
  rw [real_inner_self_eq_norm_sq] at h
  have h' : ⟪total ρ Bwords v,v⟫ = 343 * ‖avg ρ Bwords v‖^2 := by
    rw [h,real_inner_comm,avg,real_inner_smul_right,B_len]
    norm_num
    ring
  rw [← real_inner_self_eq_norm_sq,← hs,← total_cross,total_perm ρ S_convolve,
    total_append,total_copies,total_copies,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,h']
  norm_num
  ring

theorem S_bound (v : V) :
    2 * ⟪total ρ Swords v,v⟫ ≤ 28 * ‖v‖^2 + 441 * ‖avg ρ Bwords v‖^2 := by
  have h := sq_nonneg ‖total ρ Swords v - (14:ℝ) • v‖
  rw [norm_sub_sq_real,S_square,real_inner_smul_right,norm_smul,Real.norm_of_nonneg
    (show (0:ℝ) ≤ 14 by norm_num)] at h
  linarith

theorem T_symm (v w : V) : ⟪total ρ Twords v,w⟫ = ⟪v,total ρ Twords w⟫ :=
  total_symm ρ refls a a_sq v w

theorem T_square (v : V) :
    ‖total ρ Twords v‖^2 = 8 * ‖v‖^2 + ⟪total ρ (cyc r 73) v,v⟫ := by
  have he : total ρ (List.replicate 8 1) v = (8:ℝ) • v := by
    rw [total,List.map_replicate,List.sum_replicate,act_one]
    exact (Nat.cast_smul_eq_nsmul ℝ 8 v).symm.trans (by norm_num)
  rw [← real_inner_self_eq_norm_sq,← T_symm ρ,← total_cross,
    total_perm ρ T_convolve,total_append,he,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]

theorem T_bound (v : V) (h : ∀ w, Ax ρ w → ⟪v,w⟫ = 0) :
    ⟪total ρ Twords v,v⟫ ≤ 3 * ‖v‖^2 := by
  let u := total ρ (cyc r 73) v
  have hr : ρ r u = u := cyc_fixed ρ r73 v
  have ht : Ax ρ (u+ρ t u) := by
    constructor
    · rw [map_add,hr,rotated ρ hr]
    rw [map_add,← act_mul,← pow_two,t2,act_one,add_comm]
  have ha := h _ ht
  rw [inner_add_right] at ha
  have he : total ρ Twords u = (9:ℝ) • (ρ t u) := by
    have hf (i : ℕ) : ρ (a i) u = ρ t u := by rw [a,act_mul,fixed_pow ρ hr]
    simp only [total,Twords,List.map_map,comp_def,hf]
    rw [List.map_const',List.sum_replicate]
    exact (Nat.cast_smul_eq_nsmul ℝ refls.length _).symm.trans (by
      rw [show refls.length = 9 from rfl]; norm_num)
  have hu : ‖u‖^2 = 73 * ⟪v,u⟫ := by
    rw [real_inner_comm u v]
    simpa [u] using cyc_sq ρ r73 v
  have hc : ⟪total ρ Twords v,u⟫ = 9 * ⟪v,ρ t u⟫ := by
    rw [T_symm ρ,he,real_inner_smul_right]
  have hs : ‖total ρ Twords v‖^2 = 8 * ‖v‖^2 + ⟪v,u⟫ := by
    rw [T_square,real_inner_comm v u]
  have hn := sq_nonneg ‖total ρ Twords v - (3:ℝ) • v + (12/73:ℝ) • u‖
  rw [norm_add_sq_real,norm_sub_sq_real,hs,inner_sub_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,hc,
    norm_smul,norm_smul,Real.norm_of_nonneg (show (0:ℝ) ≤ 3 by norm_num),
    Real.norm_of_nonneg (show (0:ℝ) ≤ 12/73 by norm_num)] at hn
  linarith [sq_nonneg ‖v‖,sq_nonneg ‖u‖]

end
end IU1077.Cap
