module
public import StrictInitialWeights15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone.Freeze15
variable {n d k a:ℕ} {B:Set (Vec k)}
theorem FrozenBank.unit_value {L:ℝ→Vec (n+1)} {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {x p} (C:FrozenBank B n τ x p L)
    (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (i:Fin C.data.m) (live:C.data.A i≠0)
    (real:∀ᶠ t in atTop,(lin (C.diff i) (L t)).im=0) {b:ℝ}
    (l:Tendsto (fun t:ℝ=>scalarPhase (C.diff i) (fun j=>(L t j).re)-(C.slope i:ℝ)*Real.log t) atTop (𝓝 b)):
    C.s i=(C.unit i x/C.unit C.pivot x)*((Real.exp b:ℝ):ℂ):=by
  let G (t:ℝ) (i:Fin (n+1)):=(L t i).re
  let W (t:ℝ):=scaledRecord C.data.w (C.data.coeffs (τ (p t))) (expV (realShift G t))
  have expansion (j:Fin C.data.m) (hj:C.data.A j≠0):∀ᶠ t:ℝ in atTop,W t j=C.unit j (p t)*(Real.exp (score G C.data.w C.order j t):ℂ):=by
    filter_upwards [lim.eventually (C.O1.2 j hj).2.2,time,eventually_gt_atTop (0:ℝ)] with R eq ts pos
    have nz:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pos.ne'
    unfold W;rw [exp_scaled,exp_score _ _ _ _ pos]
    change (τ (p R) (C.data.A j)/τ (p R) (C.data.Q j))*_ = _
    rw [show τ (p R) (C.data.A j)/τ (p R) (C.data.Q j)=(p R 0)^C.order j*C.unit j (p R) from eq (ts.trans_ne (inv_ne_zero nz)),ts]
    ring
  have same:∀ᶠ t in atTop, ratio (scaledRecord C.data.w (C.data.coeffs (τ (p t))) (expV (L t))) C.pivot i=ratio (W t) C.pivot i:=by
    filter_upwards [real] with t e
    have h:lin (C.diff i) (L t)=lin (C.diff i) (realShift G t):=by
      rw [phase_real_lin];exact Complex.ext (real_lin ..) e
    simp only [W,ratio_exp]
    exact congrArg (fun z=>C.data.coeffs (τ (p t)) i/C.data.coeffs (τ (p t)) C.pivot * Complex.exp z) h
  have ul:=((C.O1.2 i live).1.continuousAt.tendsto.comp lim).div ((C.O1.2 _ C.live).1.continuousAt.tendsto.comp lim) (C.O1.2 _ C.live).2.1
  have el:=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp l)
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp C.limit i)
  apply (ul.mul el).congr'
  filter_upwards [same,expansion i live,expansion C.pivot C.live] with t st ei ej
  rw [st];change _=W t i/W t C.pivot
  rw [ei,ej,mul_div_mul_comm,←Complex.ofReal_div,←Real.exp_sub]
  change _*((Real.exp _:ℝ):ℂ)=_*((Real.exp _:ℝ):ℂ)
  apply congrArg (fun a:ℝ=>C.unit i (p t)/C.unit C.pivot (p t)*(Real.exp a:ℂ))
  unfold score FrozenBank.slope FrozenBank.diff scalarPhase
  simp only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring

theorem FrozenBank.pulse_survivor {F:ℝ→Vec n} {g:ℝ→Vec a} {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {x p}
    (C:FrozenBank B (n+a) τ x p (fun t=>pulse (F t) (g t))) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (M:ℕ) (r:Space a)
    (lead:∀i,Tendsto (fun t:ℝ=>(pulse (F t) (g t) i).re/t^(M+1)) atTop (𝓝 (apex (n:=n) r i)))
    (generic:∀q:Row a,scalarPhase q r=0→q=0) (i:Fin C.data.m) (surv:C.s i≠0):
    ∀t,(lin (C.diff i) (pulse (F t) (g t))).im=0:=by
  have small:=transfer_slow C.data C.h τ C.O1 p lim time _ C.pivot C.live C.s C.limit i surv
  exact fun t=>pulse_im_zero _ _ (active_zero _ small M r lead generic)
end EAC.ResultI.Phase15
end
