import PTProjected

/-! Physical separation for distinct history and row pairs at depth two.
The old-label comparison and the projected comparison use the same pair label. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer

variable (e : Tolerances) {T U : ℕ}

theorem width_min : 4096 ≤ Rule.length e 1 := by
  rw [← columns_eq]
  exact (min_slabs e).trans (Nat.le_mul_of_pos_right _ (fine_pos e))

theorem physical_crop_min (hT : (angle e 2).q ≤ T * 16) :
    8192 * (angle e 1).q ≤ T := by
  rw [denom e 1] at hT
  have hw := Nat.mul_le_mul (width_min e) (ell_min e)
  have h := Nat.mul_le_mul_right (angle e 1).q hw
  have ht := (h.trans (Nat.le_mul_of_pos_right _ (angle e 1).pos)).trans hT
  omega

theorem occupied_crop (hT : (angle e 2).q ≤ T * 16) :
    allowance (angle e 1).q (ell e 1) T + 2 * (angle e 1).q ≤ T := by
  have hq := physical_crop_min e hT
  have hl := ell_min e
  have ha := allowance_floor (angle e 1).q (ell e 1) T (by omega)
  have hd := (Nat.mul_le_mul_left (T / ell e 1) hl).trans (Nat.div_mul_le_self T (ell e 1))
  omega

theorem physical_loss (hT : (angle e 2).q ≤ T * 16) (hU : (angle e 2).q ≤ U * 16) :
    2 / (ell e 1 : ℝ) + 16 * (angle e 1).q / ↑(T + U) < (1/192 : ℝ) := by
  have hx := physical_crop_min e hT
  have hy := physical_crop_min e hU
  have hs : 16384 * (angle e 1).q ≤ T + U := by omega
  have hpos : 0 < T + U := (Nat.mul_pos (by decide) (angle e 1).pos).trans_le hs
  have hl : (1091 : ℝ) ≤ (ell e 1 : ℝ) := by exact_mod_cast ell_min e
  have hp : (0 : ℝ) < (ell e 1 : ℝ) := lt_of_lt_of_le (by norm_num) hl
  have ht : (0 : ℝ) < ↑(T + U) := by exact_mod_cast hpos
  have hsum : (16384 : ℝ) * (angle e 1).q ≤ ↑(T + U) := by exact_mod_cast hs
  have ha : 2 / (ell e 1 : ℝ) ≤ 1 / 512 := by
    rw [div_le_iff₀ hp]
    linarith only [hl]
  have hb : (16 : ℝ) * (angle e 1).q / ↑(T + U) ≤ 1 / 1024 := by
    rw [div_le_iff₀ ht]
    linarith only [hsum]
  exact lt_of_le_of_lt (add_le_add ha hb) (by norm_num)

theorem apart_of_depth_two_pair_ne (w v : Word Bits 2) (j k : Row e 2)
    (hn : (w,j) ≠ (v,k)) :
    Replacement.Apart (angle e 2).q 16 (1/64)
      (Rule.name e true 2 w j) (Rule.name e true 2 v k) := by
  intro o T p U h h' hT hU
  have hp := (projected_separation e w v j k hn h h' hT hU).2.2
  rw [name_length, real_length] at h h'
  have sep := DepthOne.oldApart_any_label e (fun h i => (h,i)) w v j k
  have hr := (Replacement.name_replacement e 1 (fun h i => (h,i)) w v j k
    (by decide) (by norm_num) (by norm_num) sep h h'
    (occupied_crop e hT) (occupied_crop e hU)).2.2
  have hl := physical_loss e hT hU
  apply le_trans _ hr.le
  norm_num only [Nat.cast_ofNat]
  linarith only [hp, hl]

end ToralAbC.Symbolic.DepthTwo
