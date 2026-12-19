module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

open MeasureTheory Set Filter
open scoped Interval
namespace FiniteOrderHelper.FreeQuantum

noncomputable def c (β Γ r : ℝ) := Real.cosh (Γ*(β-2*r)) / Real.cosh (β*Γ)
noncomputable def s (β Γ r : ℝ) := Real.sinh (Γ*(β-2*r)) / Real.cosh (β*Γ)
noncomputable def I (β Γ : ℝ) (p : ℕ) := ∫ x in (0:ℝ)..β/2, c β Γ x ^ p
noncomputable def z (β Γ : ℝ) := 1 / Real.cosh (β*Γ)^2

lemma hyp_id (β Γ x : ℝ) : (s β Γ x)^2 = (c β Γ x)^2 - z β Γ := by
  unfold s c z
  rw [div_pow, div_pow, ← sub_div]
  congr 1
  linarith [Real.cosh_sq_sub_sinh_sq (Γ*(β-2*x))]

lemma deriv_c (β Γ x : ℝ) :
    HasDerivAt (c β Γ) (-2*Γ*s β Γ x) x := by
  have h : HasDerivAt (fun y : ℝ => Γ*(β-2*y)) (Γ*(0-2*1)) x :=
    (((hasDerivAt_const x β).sub ((hasDerivAt_id x).const_mul 2)).const_mul Γ)
  convert (((Real.hasDerivAt_cosh _).comp x h).div_const (Real.cosh (β*Γ))) using 1 <;>
    first | rfl | (unfold s; ring)

lemma deriv_s (β Γ x : ℝ) :
    HasDerivAt (s β Γ) (-2*Γ*c β Γ x) x := by
  have h : HasDerivAt (fun y : ℝ => Γ*(β-2*y)) (Γ*(0-2*1)) x :=
    (((hasDerivAt_const x β).sub ((hasDerivAt_id x).const_mul 2)).const_mul Γ)
  convert (((Real.hasDerivAt_sinh _).comp x h).div_const (Real.cosh (β*Γ))) using 1 <;>
    first | rfl | (unfold c; ring)

lemma primitive (β Γ x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => c β Γ t^(n+1) * s β Γ t)
     (-2*Γ*(((n:ℝ)+2)*c β Γ x^(n+2)-((n:ℝ)+1)*z β Γ*c β Γ x^n)) x := by
  have h := ((deriv_c β Γ x).pow (n+1)).mul (deriv_s β Γ x)
  apply h.congr_deriv
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
  rw [show n + 2 = n+1+1 by omega, pow_succ (c β Γ x) (n+1), pow_succ (c β Γ x) n]
  linear_combination (-2*Γ*((n:ℝ)+1)*c β Γ x^n) * hyp_id β Γ x

/-- Exact identity, with no localization, entropy or asymptotic hypothesis. -/
theorem recurrence (β Γ : ℝ) (hΓ : 0 < Γ) (n : ℕ) :
    ((n:ℝ)+2)*I β Γ (n+2) = Real.tanh (β*Γ)/(2*Γ) +
     ((n:ℝ)+1)*z β Γ*I β Γ n := by
  have hc : Continuous (c β Γ) := continuous_iff_continuousAt.mpr
    (fun x => (deriv_c β Γ x).continuousAt)
  have hI (j : ℕ) : IntervalIntegrable (fun x => c β Γ x ^ j) volume 0 (β/2) :=
    (hc.pow j).intervalIntegrable ..
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => c β Γ t^(n+1)*s β Γ t)
    (a := (0:ℝ)) (b := β/2) (fun x _ => primitive β Γ x n)
    (((hc.pow (n+2)).const_mul _ |>.sub ((hc.pow n).const_mul _)).const_mul _ |>.intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
       ((hI (n+2)).const_mul _) ((hI n).const_mul _),
       intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hs : s β Γ (β/2) = 0 := by simp [s, show β-2*(β/2)=0 by ring]
  have hs0 : s β Γ 0 = Real.tanh (β*Γ) := by
    simp [s, mul_comm Γ β, Real.tanh_eq_sinh_div_cosh]
  have hc0 : c β Γ 0 = 1 := by simp [c, mul_comm Γ β, (Real.cosh_pos _).ne']
  rw [hs, hs0, hc0, one_pow, one_mul, mul_zero, zero_sub] at h
  unfold I
  field_simp [ne_of_gt hΓ]
  linarith only [h]

end FiniteOrderHelper.FreeQuantum
#print axioms FiniteOrderHelper.FreeQuantum.recurrence
