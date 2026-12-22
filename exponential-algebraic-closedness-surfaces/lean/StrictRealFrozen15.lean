module
public import StrictScoreLimits15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone.Freeze15
variable {a d N m q:ℕ} {B:Set (Vec a)}
def realShift (G:ℝ→Space N) (t:ℝ):Vec N:=fun i=>(G t i:ℂ)
theorem weight_real (G:ℝ→Space N) (w:HExp q N m) (i:Fin m) (t:ℝ):
    ((scalarPhase (exponentRow w i) (G t):ℝ):ℂ)=weightForm w i (realShift G t):=by
  simp only [scalarPhase,weightForm,realShift,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
theorem exp_score (G:ℝ→Space N) (w:HExp q N m) (k:Fin m→ℤ) (i:Fin m) {t:ℝ} (pos:0<t):
    ((Real.exp (score G w k i t):ℝ):ℂ)=(t:ℂ)⁻¹^(k i)*Complex.exp (weightForm w i (realShift G t)):=by
  have ne:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pos.ne'
  rw [score,Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_intCast,weight_real,
    Complex.ofReal_log pos.le,Complex.exp_sub,Complex.exp_int_mul,Complex.exp_log ne,inv_zpow,div_eq_mul_inv,mul_comm]

/-- All normalized complex coordinates of a real-translated frozen bank have limits
on the whole tail, not just after diagonal extraction. The pivot and all survivors
are computed from definable SCORE differences and the actual analytic units at the center. -/
theorem real_frozen (c:ChowData B N) (h:CoordRing B) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (x:Vec (d+1))
    {k:Fin c.m→ℤ} {u:Fin c.m→Vec (d+1)→ℂ} (O1:CoefficientsOn τ c.A c.Q h x k u)
    (live:∃i,c.A i≠0) (p:ℝ→Vec (d+1)) (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (G:ℝ→Space (N+1)) (cg:unaryCurve G):
    ∃j,c.A j≠0 ∧ ∃s:Vec c.m,s j=1 ∧Tendsto (fun t=>ratio (scaledRecord c.w (c.coeffs (τ (p t))) (expV (realShift G t))) j) atTop (𝓝 s):=by
  classical
  obtain ⟨j,jok,_,lims⟩:=fixed_score_pivot cg c.w k {i|c.A i≠0} live
  have jn:c.A j≠0:=jok
  let scaled (t:ℝ):=scaledRecord c.w (c.coeffs (τ (p t))) (expV (realShift G t))
  have expand (i:Fin c.m) (hi:c.A i≠0):∀ᶠ t:ℝ in atTop,scaled t i=u i (p t)*(Real.exp (score G c.w k i t):ℂ):=by
    filter_upwards [lim.eventually (O1.2 i hi).2.2,time,eventually_gt_atTop (0:ℝ)] with R eq ts pos
    have nz:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pos.ne'
    unfold scaled;rw [exp_scaled,exp_score _ _ _ _ pos]
    change (τ (p R) (c.A i)/τ (p R) (c.Q i))*_=_
    rw [show τ (p R) (c.A i)/τ (p R) (c.Q i)=(p R 0)^k i*u i (p R) from eq (ts.trans_ne (inv_ne_zero nz)),ts]
    ring
  have coord (i:Fin c.m):∃z:ℂ,Tendsto (fun t=>scaled t i/scaled t j) atTop (𝓝 z):=by
    by_cases hi:c.A i=0
    · exact ⟨0,by simpa only [scaled,exp_scaled,ChowData.coeffs,hi,map_zero,zero_div,zero_mul] using
          (tendsto_const_nhds (x:=(0:ℂ)) (f:=atTop (α:=ℝ)))⟩
    obtain ⟨s,_,sl⟩:=lims i hi
    have oi:=O1.2 i hi
    have oj:=O1.2 j jn
    have ul:=(oi.1.continuousAt.tendsto.comp lim).div (oj.1.continuousAt.tendsto.comp lim) oj.2.1
    have el:=Complex.continuous_ofReal.continuousAt.tendsto.comp sl
    refine ⟨_,(ul.mul el).congr' ?_⟩
    filter_upwards [expand i hi,expand j jn] with R ei ej
    change _=scaled R i/scaled R j
    rw [ei,ej];simp only [Function.comp_apply,Pi.div_apply,Real.exp_sub,Complex.ofReal_div,mul_div_mul_comm]
  choose s sl using coord
  have lg:Tendsto (fun t=>ratio (scaled t) j) atTop (𝓝 s):=tendsto_pi_nhds.mpr sl
  have nze:∀ᶠ t:ℝ in atTop,scaled t j≠0:=by
    filter_upwards [expand j jn,lim.eventually ((O1.2 j jn).1.continuousAt.eventually_ne (O1.2 j jn).2.1)] with R js un
    rw [js];exact mul_ne_zero un (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have one:Tendsto (fun t=>scaled t j/scaled t j) atTop (𝓝 (1:ℂ)):=
    tendsto_const_nhds.congr' (nze.mono fun t ne=>(div_self ne).symm)
  exact ⟨j,jn,s,tendsto_nhds_unique (sl j) one,lg⟩
end EAC.ResultI.Phase15
end
