module
public import StrictMovingCode15
public import Advances
@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace EAC.ResultI.Phase15
open Count.HP
variable {n k:ℕ} {J:Type} [Finite J]
def realJac (F:ℝ×Space n→Space k) (z:ℝ×Space n):Space n→L[ℝ]Space k:=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ (Space n))
theorem level_bound (F:ℝ×Space n→Space k) (r:Space n) (cd:ContDiffAt ℝ 1 F (0,r)) (zero:F (0,r)=0):
    ∃D:ℝ,0<D ∧∀ᶠ R:ℝ in atTop,‖F (R⁻¹,r)‖≤D/R:=by
  have lin:DifferentiableAt ℝ (fun u:ℝ=>F (u,r)) 0:=
    (cd.differentiableAt one_ne_zero).comp 0 (differentiableAt_id.prodMk (differentiableAt_const r))
  obtain ⟨D,dp,ev⟩:=isBigO_iff'.mp lin.isBigO_sub
  refine ⟨D,dp,?_⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually ev,eventually_gt_atTop (0:ℝ)] with R bound rp
  simpa only [zero,sub_zero,Real.norm_eq_abs,abs_inv,abs_of_pos rp,div_eq_mul_inv] using bound
theorem level_derivative (F:ℝ×Space n→Space k) (r:Space n) (cd:ContDiffAt ℝ 1 F (0,r)) {rad:ℝ→ℝ}
    (sm:Tendsto rad atTop (𝓝 0)) {e:ℝ} (ep:0<e):
    ∀ᶠ R:ℝ in atTop,∀x∈closedBall r (rad R),DifferentiableAt ℝ (fun v=>F (R⁻¹,v)) x ∧
      ‖fderiv ℝ (fun v=>F (R⁻¹,v)) x-realJac F (0,r)‖≤e:=by
  let M:((ℝ×Space n)→L[ℝ]Space k)→L[ℝ](Space n→L[ℝ]Space k):=
    (ContinuousLinearMap.compL ℝ (Space n) (ℝ×Space n) (Space k)).flip (ContinuousLinearMap.inr ℝ ℝ (Space n))
  have ct:ContinuousAt (realJac F) (0,r):=M.continuous.continuousAt.comp (cd.continuousAt_fderiv one_ne_zero)
  have dt:∀ᶠ z in 𝓝 ((0:ℝ),r),DifferentiableAt ℝ F z:=(cd.eventually (by norm_num)).mono fun _ e=>e.differentiableAt one_ne_zero
  obtain ⟨s,sp,mem⟩:=Metric.mem_nhds_iff.mp (dt.and (ct.tendsto.eventually (ball_mem_nhds _ ep)))
  filter_upwards [tendsto_inv_atTop_zero.eventually (Metric.ball_mem_nhds (0:ℝ) sp),sm.eventually_lt_const sp] with R ts rs x hx
  have hit:((R⁻¹,x):ℝ×Space n) ∈ ball (0,r) s:=by
    exact max_lt ts (lt_of_le_of_lt (mem_closedBall.mp hx) rs)
  obtain ⟨dh,close⟩:=mem hit
  have der:=dh.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) R⁻¹ x)
  refine ⟨der.differentiableAt,?_⟩
  change ‖fderiv ℝ (F ∘ Prod.mk R⁻¹) x - realJac F (0,r)‖≤e
  rw [der.fderiv];change ‖realJac F (R⁻¹,x)-realJac F (0,r)‖≤e
  simpa only [dist_eq_norm] using close.le

/-- Genuine shrinking-radius physical nonlinear zero from the balanced fan's
ordinary translated ray and the C¹ germ at (0,r). The derivative and level-bias
estimates are consequences, not extra hypotheses at moving scales. -/
theorem level_from_ray (P:J→Tropical.Cell (Space n)) (F:ℝ×Space n→Space k) (r:Space n)
    (cd:ContDiffAt ℝ 1 F (0,r)) (zero:F (0,r)=0) (M:ℕ) (mp:0<M)
    (dim:Tropical.PureDim (F:=Space k) P) (bal:Tropical.Balanced P) {C:ℝ} (cp:0<C)
    (bound:Tropical.Bound P (realJac F (0,r)) C)
    (v:Space n) (ray:∀s:ℝ,0≤s→v+s • r∈Tropical.retained P (realJac F (0,r))):
    ∃K:ℝ,0<K ∧∀ᶠ R:ℝ in atTop,∃y∈Tropical.scale (Real.log R/R^M) (Tropical.retained P (realJac F (0,r))),
      ‖y-r‖≤width M K R ∧F (R⁻¹,y)=0:=by
  let N:=realJac F (0,r)
  obtain ⟨D,dp,err⟩:=level_bound F r cd zero
  let L:ℝ:=‖v‖+2*C*((‖N‖+1/(2*C))*‖v‖)
  let K:ℝ:=1+L+2*C*D
  have Lp:0≤L:=by dsimp [L]; positivity
  have Kp:0<K:=by dsimp [K];positivity
  obtain deriv:=level_derivative F r cd (width_zero M mp K) (show 0<1/(2*C) by positivity)
  refine ⟨K,Kp,?_⟩
  filter_upwards [err,deriv,eventually_gt_atTop (1:ℝ)] with R bias df hr
  have rp:0<R:=zero_lt_one.trans hr
  let l:=Real.log R/R^M
  have lp:0<l:=div_pos (Real.log_pos hr) (pow_pos rp _)
  have bgt:l*‖v‖+2*C*(D/R+(‖N‖+1/(2*C))*(l*‖v‖))≤width M K R:=by
    have b1:2*C*D≤K:=by dsimp [K];linarith
    have b2:L≤K:=by dsimp [K];nlinarith [mul_nonneg cp.le dp.le]
    change _≤ K*(1/R + l)
    calc _ = (2*C*D)*(1/R)+L*l := by dsimp [L];ring
         _ ≤ K*(1/R)+K*l:=add_le_add (mul_le_mul_of_nonneg_right b1 (by positivity)) (mul_le_mul_of_nonneg_right b2 lp.le)
         _ = _ := by ring
  simpa only [one_smul] using Tropical.nonlinear_level P N dim bal cp bound r v ray (fun x=>F (R⁻¹,x))
    (A:=1) zero_le_one lp (by simpa only [one_smul] using bias) bgt
    (fun x hx=>(df x (by simpa using hx)).1) (fun x hx=>(df x (by simpa using hx)).2)
end EAC.ResultI.Phase15
end
