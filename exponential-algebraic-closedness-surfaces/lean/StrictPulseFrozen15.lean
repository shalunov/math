module
public import StrictRealFrozen15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone.Freeze15
variable {d n a k N m q:ℕ} {B:Set (Vec k)}
theorem ratio_exp (w:HExp q N m) (c:Vec m) (L:Vec N) (i j:Fin m):
    ratio (scaledRecord w c (expV L)) j i=c i/c j*Complex.exp (lin (exponentRow w i-exponentRow w j) L):=by
  have eq:lin (exponentRow w i-exponentRow w j) L=weightForm w i L-weightForm w j L:=by
    simp [lin,weightForm,sub_mul,Finset.sum_sub_distrib]
  simp only [ratio,exp_scaled,mul_div_mul_comm,eq,Complex.exp_sub]
theorem real_lin (q:Row N) (x:Vec N):(lin q x).re=scalarPhase q (fun j=>(x j).re):=by
  simp [lin,scalarPhase,Complex.mul_re]
theorem phase_real_lin (q:Row N) (G:ℝ→Space N) (t:ℝ):
    lin q (realShift G t)=(scalarPhase q (G t):ℂ):=by
  simp [lin,realShift,scalarPhase,Complex.ofReal_sum]
theorem pulse_im_zero {q:Row (n+a+1)} (p:Vec n) (g:Vec a) (z:blockAct q=0):
    (lin q (pulse p g)).im=0:=by
  have zero (i:Fin a):q (Fin.natAdd n i).succ=0:=congrFun z i
  simp [im_lin,scalarPhase,pulse,Fin.sum_univ_succ,Fin.sum_univ_add,zero]
theorem frozen_pulse (c:ChowData B (n+a)) (h:CoordRing B) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (x:Vec (d+1))
    {k₀:Fin c.m→ℤ} {u:Fin c.m→Vec (d+1)→ℂ} (O1:CoefficientsOn τ c.A c.Q h x k₀ u)
    (live:∃i,c.A i≠0) (p:ℝ→Vec (d+1)) (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (F:ℝ→Vec n) (g:ℝ→Vec a) (G:ℝ→Space (n+a+1)) (cg:unaryCurve G)
    (agree:∀ᶠ t in atTop,G t=fun i=>(pulse (F t) (g t) i).re)
    (M:ℕ) (r:Space a) (leading:∀i,Tendsto (fun t:ℝ=>G t i/t^(M+1)) atTop (𝓝 (apex (n:=n) r i)))
    (generic:∀h:Row a,scalarPhase h r=0→h=0):
    ∃j,c.A j≠0 ∧ ∃s:Vec c.m,s j=1 ∧Tendsto (fun t=>ratio (scaledRecord c.w (c.coeffs (τ (p t))) (expV (pulse (F t) (g t)))) j) atTop (𝓝 s):=by
  obtain ⟨j,jn,s,sj,rl⟩:=real_frozen c h τ x O1 live p lim time G cg
  refine ⟨j,jn,s,sj,tendsto_pi_nhds.mpr (fun i=>?_)⟩
  let q:=exponentRow c.w i-exponentRow c.w j
  have lead (i):Tendsto (fun t:ℝ=>(realShift G t i).re/t^(M+1)) atTop (𝓝 (apex (n:=n) r i)):=leading i
  have realpart:∀ᶠ t in atTop,(lin q (pulse (F t) (g t))).re=scalarPhase q (G t):=
    agree.mono fun t eq=>by rw [real_lin,eq]
  have rr:=tendsto_pi_nhds.mp rl i
  by_cases dead:s i=0
  · rw [dead] at rr ⊢
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_zero_iff_norm_tendsto_zero.mp rr).congr'
    filter_upwards [realpart] with t eq
    simp only [ratio_exp,norm_mul,Complex.norm_exp,phase_real_lin,Complex.ofReal_re]
    rw [eq]
  · have slow:=transfer_slow c h τ O1 p lim time _ j jn s rl i dead
    have z:=active_zero _ slow M r lead generic
    apply rr.congr'
    filter_upwards [realpart] with t eq
    have l:lin q (pulse (F t) (g t))=lin q (realShift G t):=by
      rw [phase_real_lin];exact Complex.ext eq (pulse_im_zero _ _ z)
    simp only [ratio_exp];rw [l]
end EAC.ResultI.Phase15
end
