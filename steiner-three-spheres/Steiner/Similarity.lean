module
public import Steiner.Euclidean

@[expose] public section

open scoped RealInnerProductSpace
namespace Steiner.Frame
noncomputable section
open Raw Density

variable (T : Frame) (c : V) (r : ℝ)

/-- Returning a frame to any scale and position with unchanged axes. -/
def atScale (i : I) := c + r • T.v i
def drop (i : I) := 1 - ⟪T.n i,T.v i⟫

lemma drop_pos (i : I) : 0 < T.drop i := sub_pos.mpr (T.inside i)

variable {r} (hr : 0 < r)
include hr

lemma atScale_volume : orientedVolume (T.atScale c r) ≠ 0 := by
  let u := fun i => T.atScale c r i - T.atScale c r 0
  have diagonal {i : I} (h : i ≠ 0) : mul3 (T.n i).ofLp (u i).ofLp = -(r*T.drop i) := by
    rw [← ip]
    unfold u
    simp only [atScale,add_sub_add_left_eq_sub,inner_sub_right,real_inner_smul_right,
      T.incident h,drop]
    ring
  have off {i j : I} (h : i ≠ 0) (e : i ≠ j) :
      mul3 (T.n i).ofLp (u j).ofLp = 0 := by
    rw [← ip]
    simp only [u,atScale,add_sub_add_left_eq_sub,inner_sub_right,real_inner_smul_right,
      T.incident h,T.incident e,sub_self]
  suffices det (T.n 1).ofLp (T.n 2).ofLp (T.n 3).ofLp *
    det (u 1).ofLp (u 2).ofLp (u 3).ofLp ≠ 0 from right_ne_zero_of_mul this
  have eq (x y z : ℝ) : det ![x,0,0] ![0,y,0] ![0,0,z] = x*(y*z) := by simp [det,mul3,cross]
  have deg (i : I) : -(r*T.drop i) ≠ 0 := neg_ne_zero.mpr (mul_pos hr (T.drop_pos i)).ne'
  rw [mul_det,diagonal (i:=1) (by decide),diagonal (i:=2) (by decide),diagonal (i:=3) (by decide),
    off (i:=1) (j:=2) (by decide) (by decide),off (i:=1) (j:=3) (by decide) (by decide),
    off (i:=2) (j:=1) (by decide) (by decide),off (i:=2) (j:=3) (by decide) (by decide),
    off (i:=3) (j:=1) (by decide) (by decide),off (i:=3) (j:=2) (by decide) (by decide),eq]
  exact mul_ne_zero (deg _) (mul_ne_zero (deg _) (deg _))

lemma atScale_bary (x : V) (i : I) :
    Raw.bary (T.atScale c r) (c+r • x) i * T.drop i = 1 - ⟪T.n i,x⟫ := by
  obtain ⟨w,hw,hx⟩ := T.spans x
  have he : ∑ j, w j • T.atScale c r j = c + r • x := by
    simp only [atScale,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hw,one_smul]
    simp_rw [smul_comm (w _) r,← Finset.smul_sum,hx]
  rw [← he,bary_linear (T.atScale_volume c hr) hw]
  exact T.bary hw hx i

lemma atScale_coeff (i : I) :
    coeff (T.atScale c r) i = (- (r*T.drop i)⁻¹) • T.n i := by
  have h (x : V) :
      ⟪coeff (T.atScale c r) i,x⟫ = ⟪(- (r*T.drop i)⁻¹) • T.n i,x⟫ := by
    have h₀ := T.atScale_bary c hr 0 i
    have h₁ := T.atScale_bary c hr x i
    simp only [Raw.bary,inner_sub_right,inner_add_right,real_inner_smul_right,inner_zero_right] at h₀ h₁
    rw [real_inner_smul_left]
    have ht := (T.drop_pos i).ne'
    field_simp
    linear_combination h₁ - h₀
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜:=ℝ),inner_sub_left,h,sub_self]

lemma atScale_norm (i : I) :
    ‖coeff (T.atScale c r) i‖ = (r*T.drop i)⁻¹ := by
  rw [T.atScale_coeff c hr,norm_smul,T.unit,mul_one,norm_neg,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (mul_pos hr (T.drop_pos i)))]

lemma atScale_zero (i : I) : Raw.bary (T.atScale c r) c i = r * ‖coeff (T.atScale c r) i‖ := by
  have he := T.atScale_bary c hr 0 i
  rw [smul_zero,add_zero,inner_zero_right,sub_zero] at he
  rw [T.atScale_norm c hr]
  have ht := (T.drop_pos i).ne'
  field_simp
  exact he

lemma atScale_radius : radius (T.atScale c r) = r := by
  have h := sum_bary (T.atScale c r) c
  simp_rw [T.atScale_zero c hr,← Finset.mul_sum] at h
  rw [radius,div_eq_iff (Finset.sum_pos
    (fun i _ => Raw.norm_pos (T.atScale_volume c hr) i) Finset.univ_nonempty).ne']
  exact h.symm

lemma atScale_center : center (T.atScale c r) = c := by
  unfold center
  simp_rw [T.atScale_radius c hr,← T.atScale_zero c hr]
  exact reconstruction (T.atScale_volume c hr) c

lemma atScale_normed : normalized (T.atScale c r) (T.atScale_volume c hr) = T := by
  have hv : vert (T.atScale c r) = T.v := by
    funext i
    rw [vert,T.atScale_center c hr,T.atScale_radius c hr,atScale,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  have hn : outward (T.atScale c r) = T.n := by
    funext i
    rw [outward,T.atScale_norm c hr,T.atScale_coeff c hr,smul_smul,
      inv_inv,neg_mul_neg,mul_inv_cancel₀ (mul_pos hr (T.drop_pos i)).ne',one_smul]
  unfold normalized
  cases T
  congr

end
end Steiner.Frame
