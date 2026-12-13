module

public import Minkowski50.Criterion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Inhomogeneous
open Cert
variable {m : ℕ} {x : ℝ}

def iFun (m : ℕ) (x t : ℝ) := (1-t^2)^m * cos (x*t)
def jFun (m : ℕ) (x t : ℝ) := (1-t^2)^m * t * sin (x*t)
def wI (m : ℕ) (x : ℝ) := ∫ t in (-1:ℝ)..1, iFun m x t
def wJ (m : ℕ) (x : ℝ) := ∫ t in (-1:ℝ)..1, jFun m x t

@[fun_prop] lemma iFun_cont (m : ℕ) (x : ℝ) : Continuous (iFun m x) := by
  unfold iFun
  fun_prop

@[fun_prop] lemma jFun_cont (m : ℕ) (x : ℝ) : Continuous (jFun m x) := by
  unfold jFun
  fun_prop

lemma wI_base (x : ℝ) : x*wI 0 x = 2*sin x := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -1) (b:=1) (f:=fun t : ℝ => sin (x*t)) (f':=fun t => x*iFun 0 x t)
    (by
      intro t _
      simpa [iFun,mul_comm] using ((hasDerivAt_id' t).const_mul x).sin)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa [wI,two_mul] using hi

lemma wJ_base (x : ℝ) : wI 0 x - x*wJ 0 x = 2*cos x := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -1) (b:=1) (f:=fun t : ℝ => t*cos (x*t))
    (f':=fun t => iFun 0 x t-x*jFun 0 x t)
    (by
      intro t _
      convert! (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_mul x).cos using 1
      unfold iFun jFun
      ring)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    (f:=fun t => iFun 0 x t) (g:=fun t => x*jFun 0 x t)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hi
  simpa [wI,wJ,two_mul] using hi

lemma wI_step (m : ℕ) (x : ℝ) :
    x*wI (m+1) x = 2*((m:ℝ)+1)*wJ m x := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -1) (b:=1) (f:=fun t : ℝ => (1-t^2)^(m+1) * sin (x*t))
    (f':=fun t => x*iFun (m+1) x t-2*((m:ℝ)+1)*jFun m x t)
    (by
      intro t _
      convert! ((((hasDerivAt_id' t).pow 2).const_sub 1).pow (m+1)).mul
        ((hasDerivAt_id' t).const_mul x).sin using 1
      simp only [iFun,jFun,Pi.pow_apply,Pi.mul_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    (f:=fun t => x*iFun (m+1) x t) (g:=fun t => 2*((m:ℝ)+1)*jFun m x t)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  simpa [wI,wJ,sub_eq_zero] using hi

lemma wJ_step (m : ℕ) (x : ℝ) :
    (2*(m:ℝ)+3)*wI (m+1) x - 2*((m:ℝ)+1)*wI m x = x*wJ (m+1) x := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -1) (b:=1) (f:=fun t : ℝ => (1-t^2)^(m+1) * t * cos (x*t))
    (f':=fun t => (2*(m:ℝ)+3)*iFun (m+1) x t-2*((m:ℝ)+1)*iFun m x t-x*jFun (m+1) x t)
    (by
      intro t _
      convert! (((((hasDerivAt_id' t).pow 2).const_sub 1).pow (m+1)).mul
        (hasDerivAt_id' t)).mul ((hasDerivAt_id' t).const_mul x).cos using 1
      simp only [iFun,jFun,Pi.pow_apply,Pi.mul_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ _ m]
      ring)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    (f:=fun t => (2*(m:ℝ)+3)*iFun (m+1) x t-2*((m:ℝ)+1)*iFun m x t) (g:=fun t => x*jFun (m+1) x t)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub
    (f:=fun t => (2*(m:ℝ)+3)*iFun (m+1) x t) (g:=fun t => 2*((m:ℝ)+1)*iFun m x t)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  simpa only [wI,wJ,one_pow,neg_sq,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,
    sub_eq_zero] using hi

lemma wI_zero (m : ℕ) : (2*(m:ℝ)+3)*wI (m+1) 0 = 2*((m:ℝ)+1)*wI m 0 := by
  simpa only [zero_mul,sub_eq_zero] using wJ_step m 0

lemma wI_pos (m : ℕ) : 0 < wI m 0 := by
  induction m with
  | zero => simpa using (show 0 < wI 0 0 - 0*wJ 0 0 by rw [wJ_base]; norm_num)
  | succ m ih =>
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*(m:ℝ)+3)
    rw [wI_zero]; positivity

end Inhomogeneous
end
