module
public import WeightedJensenSlope16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Real MeromorphicOn
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
/-- A nonnegative continuous logarithmic cutoff; unlike a sharp circle
its divisor pairing has no boundary-atom exception. -/
def taper (c:ℂ)(a b:ℝ)(z:ℂ):ℝ:=if z=c then 1 else max 0 (min 1 ((b-Real.log ‖c-z‖)/(b-a)))
theorem kernel_difference {a b:ℝ}(ab:a<b)(c z:ℂ):kernel c (Real.exp b) z-kernel c (Real.exp a) z=(b-a)*taper c a b z:=by
  rcases eq_or_ne z c with rfl|n
  · simp [kernel,weight,taper,mem_closedBall_self,(Real.exp_pos _).le]
  have pos:0<‖c-z‖:=norm_pos_iff.mpr (sub_ne_zero.mpr n.symm)
  let s:=Real.log ‖c-z‖
  have inside (v:ℝ):z∈closedBall c (Real.exp v) ↔s≤v:=by
    rw [mem_closedBall,dist_comm,dist_eq_norm];exact (Real.log_le_iff_le_exp pos).symm
  have w(v:ℝ):weight c (Real.exp v) z=v-s:=by
    rw [weight,if_neg n,Real.log_mul (Real.exp_ne_zero _) (inv_ne_zero pos.ne'),Real.log_exp,Real.log_inv];rfl
  by_cases h:s≤a
  · have t:(1:ℝ)≤(b-s)/(b-a):=(le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith)
    simp only [kernel,if_pos ((inside _).mpr h),if_pos ((inside _).mpr (h.trans ab.le)),w,taper,if_neg n]
    change b-s-(a-s)=(b-a)*max 0 (min 1 ((b-s)/(b-a)))
    rw [min_eq_left t,max_eq_right zero_le_one];ring
  · by_cases H:s≤b
    · have lo:0≤(b-s)/(b-a):=div_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr ab.le)
      have hi:(b-s)/(b-a)≤1:=(div_le_one (sub_pos.mpr ab)).mpr (by linarith [lt_of_not_ge h])
      simp only [kernel,if_neg (fun x=>h ((inside _).mp x)),if_pos ((inside _).mpr H),w,sub_zero,taper,if_neg n]
      change b-s=(b-a)*max 0 (min 1 ((b-s)/(b-a)))
      rw [min_eq_right hi,max_eq_right lo];field_simp
    · have neg:(b-s)/(b-a)≤0:=div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge H)) (sub_nonneg.mpr ab.le)
      simp only [kernel,if_neg (fun x=>h ((inside _).mp x)),if_neg (fun x=>H ((inside _).mp x)),sub_self,taper,if_neg n]
      change 0=(b-a)*max 0 (min 1 ((b-s)/(b-a)))
      rw [min_eq_right (neg.trans zero_le_one),max_eq_left neg,mul_zero]
theorem local_divisor_taper {f:ℂ→ℂ}{c:ℂ}{a b R:ℝ}(ab:a<b)(lim:Real.exp b≤R)(hol:AnalyticOnNhd ℂ f (closedBall c R)):
    (∑z∈bank f c R,(orderAt f c R z:ℝ)*taper c a b z)=
      (circleAverage (fun z=>Real.log ‖f z‖) c (Real.exp b)-circleAverage (fun z=>Real.log ‖f z‖) c (Real.exp a))/(b-a):=by
  rw [jensen_bank (Real.exp_pos b) lim hol,jensen_bank (Real.exp_pos a) ((Real.exp_le_exp.mpr ab.le).trans lim) hol]
  apply (eq_div_iff (sub_pos.mpr ab).ne').mpr
  rw [add_sub_add_right_eq_sub,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro z _
  rw [←mul_sub,kernel_difference ab];ring
end EAC.ResultI.Weighted15.Divisor16
end
