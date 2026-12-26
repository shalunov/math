import IU1075Ball
import IU1075Gram

/-! The signed coefficient interpretation of the exact integer data.
The 12 generator indices have inverse partners, so a displacement of
a word of length at most 4 has square at most 16 times the energy. -/
namespace IU1075.Cert
noncomputable section
open Source Elementary Spectral
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

def d (i : Index) : ℝ := coeff i.val

theorem weighted {W : Type} [AddCommGroup W] [Module ℝ W] (f : Index → W) :
    ∑ i, d i • f i = ∑ j : Fin 12, (f 0 - f (col j)) := by
  have tail (i : Fin 108) : d (Fin.natAdd 12 i).succ = 0 := by
    have h : ¬12 + i.val + 1 ≤ 12 := by omega
    simp only [d,coeff,Fin.val_succ,Fin.val_natAdd,Nat.succ_ne_zero,ite_false,h,Int.cast_zero]
  have middle (i : Fin 12) : d (Fin.castAdd 108 i).succ = -1 := by
    have h : i.val + 1 ≤ 12 := by omega
    simp [d,coeff,h]
  have hd : d 0 = 12 := by norm_num [d,coeff]
  rw [Fin.sum_univ_succ,Fin.sum_univ_add (a := 12) (b := 108)]
  simp only [tail,middle,hd,zero_smul,Finset.sum_const_zero,add_zero,neg_smul,one_smul,
    Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,sub_eq_add_neg]
  rw [← Nat.cast_smul_eq_nsmul ℝ 12]
  norm_num
  rfl

theorem d_zero : ∑ i, d i = 0 := by
  simpa using weighted (fun _ => (1 : ℝ))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : SL →* V ≃ₗᵢ[ℂ] V) (v : V)

def cost (a : SL) : ℝ := ‖ρ a v - v‖^2

theorem cost_inv (a : SL) : cost ρ v a⁻¹ = cost ρ v a := by
  have e : ρ a (ρ a⁻¹ v) = v := by
    change (ρ a * ρ a⁻¹) v = _
    rw [←map_mul,mul_inv_cancel,map_one]
    rfl
  unfold cost
  rw [← (ρ a).norm_map (ρ a⁻¹ v - v),map_sub,e,norm_sub_rev]

theorem gen_le (i : Fin 12) : cost ρ v (generators i) ≤ ⟪lap ρ v,v⟫_ℝ := by
  have ne : opp i ≠ i := by fin_cases i <;> decide
  have h : ∑ j ∈ ({opp i,i} : Finset (Fin 12)), cost ρ v (generators j) ≤
      ∑ j : Fin 12, cost ρ v (generators j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair ne,inverse,cost_inv] at h
  unfold cost at *
  rw [energy] at h
  linarith

theorem cost_triangle (a b : SL) :
    cost ρ v (a*b) ≤ 2 * (cost ρ v a + cost ρ v b) := by
  have h : ‖ρ (a*b) v - v‖ ≤ ‖ρ b v - v‖ + ‖ρ a v - v‖ := by
    rw [map_mul]
    have tri := dist_triangle (ρ a (ρ b v)) (ρ a v) v
    simp only [dist_eq_norm] at tri
    refine tri.trans ?_
    change ‖ρ a (ρ b v) - ρ a v‖ + _ ≤ _
    rw [←map_sub,(ρ a).norm_map]
  unfold cost
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith [sq_nonneg (‖ρ b v - v‖ - ‖ρ a v - v‖)]

theorem word_le (i : Index) : cost ρ v (word i) ≤ 4 * ⟪lap ρ v,v⟫_ℝ := by
  have h := positive ρ v
  unfold word
  split
  · simp [cost]
    exact h
  split
  · exact (gen_le ρ v _).trans (by linarith)
  exact (cost_triangle ρ v _ _).trans (by linarith [gen_le ρ v (first i.val),gen_le ρ v (last i.val)])

def C (i j : Index) : ℝ := cost ρ v ((word i)⁻¹ * word j)

theorem C_le (i j : Index) : C ρ v i j ≤ 16 * ⟪lap ρ v,v⟫_ℝ := by
  apply (cost_triangle ρ v _ _).trans
  rw [cost_inv]
  linarith [word_le ρ v i,word_le ρ v j]

theorem C_zero : C ρ v 0 0 = 0 := by simp [C,cost]

theorem C_inner (i j : Index) :
    C ρ v i j = 2 * ‖v‖^2 - 2 * ⟪ρ (word i) v,ρ (word j) v⟫_ℝ := by
  let a := word i
  let b := word j
  have e : ρ a (ρ (a⁻¹*b) v) = ρ b v := by
    change (ρ a * ρ (a⁻¹*b)) v = _
    rw [← map_mul,mul_inv_cancel_left]
  change ‖ρ (a⁻¹*b) v - v‖^2 = 2 * ‖v‖^2 - 2 * ⟪ρ a v,ρ b v⟫_ℝ
  rw [← (ρ a).norm_map (ρ (a⁻¹*b) v - v),map_sub,e,norm_sub_rev,norm_sub_sq_real,
    (ρ a).norm_map,(ρ b).norm_map]
  ring

theorem linear_cost : ∑ j, d j * C ρ v 0 j = -(2 * ⟪lap ρ v,v⟫_ℝ) := by
  have h := weighted (C ρ v 0)
  simp only [smul_eq_mul,C_zero,zero_sub,Finset.sum_neg_distrib] at h
  rw [h,←energy]
  have w : word 0 = 1 := rfl
  simp only [C,w,inv_one,one_mul,col_word,cost]

theorem inner_square (w : Index → ℝ) :
    ∑ i, ∑ j, w i * w j * ⟪ρ (word i) v,ρ (word j) v⟫_ℝ =
      ‖∑ i, w i • ρ (word i) v‖^2 := by
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]

theorem quadratic_cost (m : Index → Index → ℝ) (hz : ∀ i, ∑ j, m i j = 0) :
    ∑ i, ∑ j, m i j * C ρ v i j =
      -2 * ∑ i, ∑ j, m i j * ⟪ρ (word i) v,ρ (word j) v⟫_ℝ := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [C_inner,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hz,zero_mul,zero_sub]
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lap_cost : ∑ i, ∑ j, d i * d j * C ρ v i j = -2 * ‖lap ρ v‖^2 := by
  have h := weighted (fun i => ρ (word i) v)
  have w : word 0 = 1 := rfl
  simp only [col_word,w,map_one] at h
  rw [quadratic_cost ρ v (fun i j => d i * d j) (fun i => by rw [← Finset.mul_sum,d_zero,mul_zero]),
    inner_square,h,lap_apply]
  rfl

end
end IU1075.Cert
