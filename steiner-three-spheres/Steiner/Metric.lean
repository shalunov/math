module
public import Steiner.Frame

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

namespace Frame
variable (T : Frame)

theorem gram_pos {i j : I} (ij : i ≠ j) : 0 < T.A i ^ 2 * T.A j ^ 2 - T.c i j ^ 2 := by
  have hb := T.A_gt j
  have hb' : 0 < T.A j ^ 2 := by nlinarith
  have hd : (T.A j ^ 2) • T.v i - T.c i j • T.v j ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    obtain ⟨l, li, lj, _⟩ := fourth i j j
    have hc := congrArg (fun x => ⟪T.n l, x⟫) he
    simp only [real_inner_smul_right, T.incident li, T.incident lj, mul_one] at hc
    rw [← hc] at he
    exact T.v_ne ij (smul_right_injective V hb'.ne' he)
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hd)
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_left,
     norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
     sq_abs, sq_abs] at hp
  apply (mul_pos_iff_of_pos_right hb').mp
  unfold c A at *
  linarith only [hp]

theorem vertex_gap {i j : I} (_ij : i ≠ j) {y : ℝ} (hy : y < 1) :
    0 < T.A i ^ 2 + y^2 * T.A j ^ 2 - 2 * y * T.c i j - (1-y)^2 := by
  let u := T.v i - y • T.v j
  obtain ⟨k, ki, kj, _⟩ := fourth i j j
  obtain ⟨l, li, lj, lk⟩ := fourth i j k
  have hm : 0 < 1-y := sub_pos.mpr hy
  obtain ⟨a, ai, aj, hu⟩ : ∃ a : I, a ≠ i ∧ a ≠ j ∧ u ≠ (1-y) • T.n a := by
    by_cases hk : u = (1-y) • T.n k
    · exact ⟨l, li, lj, fun he => T.n_ne lk (smul_right_injective V hm.ne' (he.symm.trans hk))⟩
    exact ⟨k, ki, kj, hk⟩
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
  have he : ⟪u, T.n a⟫ = 1-y := by
    rw [real_inner_comm]
    simp only [u, inner_sub_right, real_inner_smul_right, T.incident ai, T.incident aj, mul_one]
  rw [norm_sub_sq_real, real_inner_smul_right, he, norm_smul, Real.norm_eq_abs,
    T.unit, mul_one, sq_abs] at hp
  dsimp [u] at hp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hp
  unfold A c
  linarith only [hp]

end Frame
end Steiner
