import IU1077Angle
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace IU1077.Cap
noncomputable section
open Function
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (ρ : E →* V ≃ₗᵢ[ℝ] V)

theorem avg_sub (l : List E) (u v : V) :
    avg ρ l (u-v) = avg ρ l u - avg ρ l v := by
  rw [avg,avg,avg,total_sub,smul_sub]

theorem avg_of_fixed {l : List E} (hl : 0 < l.length) (v : V) (h : Fixed ρ l v) :
    avg ρ l v = v := by
  have ht : total ρ l v = (l.length:ℝ) • v := by
    unfold total
    have he : (l.map fun g => ρ g v) = l.map (fun _ => v) :=
      List.map_congr_left fun g hg => h g hg
    rw [he,List.map_const',List.sum_replicate]
    exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  rw [avg,ht,inv_smul_smul₀]
  exact_mod_cast hl.ne'

omit ρ in
theorem pythagoras (u p v : V) (hp : ⟪p,p⟫ = ⟪u,p⟫) (hv : ⟪p,v⟫ = ⟪u,v⟫) :
    ‖u-p‖^2 + ‖p-v‖^2 = ‖u-v‖^2 := by
  rw [real_inner_self_eq_norm_sq] at hp
  simp only [norm_sub_sq_real]
  linarith

theorem nearest_A (v u : V) (hu : Ax ρ u) :
    ‖avg ρ Awords v - v‖ ≤ ‖u-v‖ := by
  have h := pythagoras v (avg ρ Awords v) u (A_orth ρ v _ (A_fixed ρ v)) (A_orth ρ v _ hu)
  rw [norm_sub_rev v (avg ρ Awords v),norm_sub_rev v u] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [sq_nonneg ‖avg ρ Awords v-u‖]

def improve (w : V) := avg ρ Bwords (avg ρ Awords w)
def err (w : V) := ‖avg ρ Awords w - w‖

theorem contraction (w : V) (hw : Bx ρ w) :
    dist w (improve ρ w) ≤ err ρ w ∧
    err ρ (improve ρ w) ≤ (99/100:ℝ) * err ρ w := by
  let u := avg ρ Awords w
  let p := avg ρ Bwords u
  have hu := A_fixed ρ w
  have he := angle ρ u w hu hw (fun q h => by rw [inner_sub_left,A_orth ρ w q h,sub_self])
  rw [avg_sub,avg_of_fixed ρ (by rw [B_len]; decide) w (all_B ρ hw)] at he
  have h := pythagoras u p w (B_orth ρ u _ (B_fixed ρ u)) (B_orth ρ u w hw)
  change 2*‖u-w‖^2 ≤ 63*‖p-w‖^2 at he
  constructor
  · change dist w p ≤ ‖u-w‖
    rw [dist_comm,dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [sq_nonneg ‖u-p‖]
  apply (nearest_A ρ p u hu).trans
  change ‖u-p‖ ≤ 99/100*‖u-w‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  linarith [sq_nonneg ‖u-w‖]

def iter (w : V) : ℕ → V
  | 0 => w
  | n+1 => improve ρ (iter w n)

theorem iter_B (w : V) (hw : Bx ρ w) (n : ℕ) : Bx ρ (iter ρ w n) := by
  cases n with
  | zero => exact hw
  | succ n => exact B_fixed ρ _

theorem rate (w : V) (hw : Bx ρ w) (n : ℕ) :
    err ρ (iter ρ w n) ≤ err ρ w * (99/100)^n := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter,pow_succ',← mul_assoc,mul_comm (err ρ w),mul_assoc]
    exact (contraction ρ _ (iter_B ρ w hw n)).2.trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

end
end IU1077.Cap
