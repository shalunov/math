module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped Interval
namespace EAC.ResultI.Phase15

def wave (f:ℝ→ℝ) (x:ℝ):ℂ:=Complex.exp ((f x:ℂ)*Complex.I)
theorem wave_norm (f:ℝ→ℝ) (x:ℝ):‖wave f x‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem wave_deriv (f:ℝ→ℝ) {x y:ℝ} (h:HasDerivAt f y x):
    HasDerivAt (wave f) (wave f x*((y:ℂ)*I)) x:= (h.ofReal_comp.mul_const I).cexp

/-- First-derivative oscillatory bound, with endpoint and total variation terms explicit.
No oscillatory integral estimate is assumed, only differentiation and integration by parts. -/
theorem oscillation_bound {a b:ℝ} (ab:a≤b) (f g w w':ℝ→ℝ)
    (df:∀x∈uIcc a b,HasDerivAt f (g x) x) (dw:∀x∈uIcc a b,HasDerivAt w (w' x) x)
    (inv:∀x∈uIcc a b,w x*g x=1)
    (iw:IntervalIntegrable w' volume a b) (ig:IntervalIntegrable g volume a b) :
    ‖∫x in a..b,wave f x‖ ≤ |w b|+|w a|+∫x in a..b,|w' x| := by
  have cont:ContinuousOn (wave f) (uIcc a b):=fun x hx=>(wave_deriv f (df x hx)).continuousAt.continuousWithinAt
  have c (x) (hx:x∈uIcc a b):HasDerivAt (fun t=>(w t:ℂ)) ((w' x:ℝ):ℂ) x:=(dw x hx).ofReal_comp
  have hi:IntervalIntegrable (fun x=>(w' x:ℂ)) volume a b:=⟨iw.1.ofReal,iw.2.ofReal⟩
  have gi:IntervalIntegrable (fun x=>(g x:ℂ)) volume a b:=⟨ig.1.ofReal,ig.2.ofReal⟩
  have gi':IntervalIntegrable (fun x=>wave f x*((g x:ℂ)*I)) volume a b:=(gi.mul_const I).continuousOn_mul cont
  have ip:=intervalIntegral.integral_mul_deriv_eq_deriv_mul c (fun x hx=>wave_deriv f (df x hx)) hi gi'
  have eq:(∫x in a..b,(w x:ℂ)*(wave f x*((g x:ℂ)*I)))=(∫x in a..b,wave f x)*I:=by
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x hx
    have rel:(w x:ℂ)*(g x:ℂ)=1:=by exact_mod_cast inv x hx
    calc _=((w x:ℂ)*(g x:ℂ))*(wave f x*I):=by ring
         _=_:=by rw [rel,one_mul]
  rw [eq] at ip
  have err:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (a:=a) (b:=b) (f:=fun x=>(w' x:ℂ)*wave f x) ab
  simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs] at err
  calc
    ‖∫x in a..b,wave f x‖ = ‖(∫x in a..b,wave f x)*I‖:=by simp
    _ = _ :=congrArg norm ip
    _ ≤ ‖(w b:ℂ)*wave f b-(w a:ℂ)*wave f a‖+‖∫x in a..b,(w' x:ℂ)*wave f x‖:=norm_sub_le _ _
    _ ≤ (‖(w b:ℂ)*wave f b‖+‖(w a:ℂ)*wave f a‖)+(∫x in a..b,|w' x|):=add_le_add (norm_sub_le _ _) err
    _ = _ :=by simp [wave_norm,Real.norm_eq_abs]

theorem monotone_variation {a b:ℝ} (w w':ℝ→ℝ) (dw:∀x∈uIcc a b,HasDerivAt w (w' x) x)
    (iw:IntervalIntegrable w' volume a b) (sign:(∀x∈uIcc a b,0≤w' x)∨(∀x∈uIcc a b,w' x≤0)) :
    (∫x in a..b,|w' x|)≤|w b|+|w a|:=by
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt dw iw
  rcases sign with s|s
  · calc _ = (∫x in a..b,w' x):=intervalIntegral.integral_congr (fun x hx=>abs_of_nonneg (s x hx))
         _ = _:=eq
         _ ≤ _:=by linarith [le_abs_self (w b),neg_le_abs (w a)]
  · calc _ = (∫x in a..b,-w' x):=intervalIntegral.integral_congr (fun x hx=>abs_of_nonpos (s x hx))
         _ = -(w b-w a):=by rw [intervalIntegral.integral_neg,eq]
         _ ≤ _:=by linarith [neg_le_abs (w b),le_abs_self (w a)]
end EAC.ResultI.Phase15
end
