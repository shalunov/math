module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Real Set
namespace Inhomogeneous.Frame
lemma cost_log {x : ℝ} (hx : 1 ≤ x) : 2*(x-1) ≤ (1+x)*log x := by
  let f := fun y => (1+y)*log y - 2*(y-1)
  have hd {y : ℝ} (hy : 1 ≤ y) : HasDerivAt f (log y -1 + y⁻¹) y := by
    have hy' : y ≠ 0 := (zero_lt_one.trans_le hy).ne'
    have hh := (((hasDerivAt_id' y).const_add 1).mul (Real.hasDerivAt_log hy')).sub
      (((hasDerivAt_id' y).sub_const 1).const_mul 2)
    convert hh using 1 <;> first | rfl | (field_simp;ring)
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y hy => (hd hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hh : 1 ≤ y := interior_subset hy
      rw [(hd hh).deriv]
      have he := log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans_le hh))
      rw [log_inv] at he
      linarith
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  unfold f at h
  rw [log_one] at h
  linarith

lemma lever {r : ℕ} {x t : ℝ} (hx : 1 ≤ x) (ht : x ≤ t) :
    (r:ℝ)*x ≤ r + (1+t)*log (x^r)/2 := by
  rw [log_pow]
  have hl := (cost_log hx).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ht (1:ℝ)) (log_nonneg hx))
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) r)]

lemma lever' {r : ℕ} {x : ℝ} (hx : 1 ≤ x) : (r:ℝ)*x ≤ r-1+x^r := by
  have h := one_add_mul_le_pow (a:=x-1) (by linarith) r
  rw [add_sub_cancel] at h
  linarith
end Inhomogeneous.Frame
