module
public import ECCountOriginalMaxUpper16
@[expose] public section
noncomputable section
open Set Metric Topology Real
open scoped Classical
namespace EACJensen16
theorem disc_variation {f:ℂ→ℂ}{r L:ℝ}(hr:0<r)(hL:0≤L)
    (ha:AnalyticOnNhd ℂ f (ball 0 (2*r)))(hb:∀z∈ball 0 (2*r),‖f z‖≤L):
    ∀s∈closedBall (0:ℂ) (r/(2*(L+1))),‖f s-f 0‖≤1:=by
  intro s hs
  have pos:0<2*(L+1):=by linarith
  have rr:r/(2*(L+1))<r:=by rw [div_lt_iff₀ pos];nlinarith [mul_nonneg (le_of_lt hr) hL]
  have sb:s∈ball (0:ℂ) r:=closedBall_subset_ball rr hs
  have der:=OldGrowth.bounded_derivative hr ha hb
  have dx:‖f s-f 0‖≤(2*L/r)*‖s-0‖:=(convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(ha z (ball_subset_ball (by linarith) hz)).differentiableAt) der (mem_ball_self hr) sb
  rw [sub_zero] at dx
  have sn:‖s‖≤r/(2*(L+1)):=by simpa only [mem_closedBall,dist_zero_right] using hs
  apply dx.trans
  calc
    _≤(2*L/r)*(r/(2*(L+1))):=by gcongr
    _≤1:=by field_simp;linarith
theorem normalized_envelope {ι:Type*}(I:Finset ι)(c z:ι→ℂ→ℂ){r L T H:ℝ}(hr:0<r)(hL:0≤L)(tp:0≤T)
    (hol:∀i∈I,AnalyticOnNhd ℂ (z i) (ball 0 (2*r)))(ph:∀i∈I,∀v∈ball 0 (2*r),‖z i v‖≤L)
    (coeff:∀i∈I,∀v∈ball 0 (2*r),‖c i v‖≤T)(height:∀i∈I,(z i 0).re≤H):
    ∀s∈closedBall (0:ℂ) (r/(2*(L+1))),‖(exp (-H):ℂ)*(∑i∈I,c i s*Complex.exp (z i s))‖≤I.card*T*exp 1:=by
  intro s hs
  have pos:0<2*(L+1):=by linarith
  have rr:r/(2*(L+1))<2*r:=by rw [div_lt_iff₀ pos];nlinarith [mul_nonneg hr.le hL]
  have small:=closedBall_subset_ball rr hs
  rw [Finset.mul_sum]
  apply (norm_sum_le ..).trans
  calc
    _≤∑_i∈I,T*exp 1:=by
      apply Finset.sum_le_sum;intro i hi
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Complex.norm_exp]
      rw [mul_left_comm,←exp_add]
      apply mul_le_mul (coeff i hi s small) (exp_le_exp.mpr ?_) (exp_pos _).le tp
      have b:=disc_variation hr hL (hol i hi) (ph i hi) s hs
      have re: (z i s).re-(z i 0).re≤1:=(Complex.re_le_norm (z i s-z i 0)).trans b
      linarith [height i hi]
    _=_:=by simp;ring
end EACJensen16
end
