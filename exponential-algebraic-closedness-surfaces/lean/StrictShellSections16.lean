module
public import WeightedFlatRadius15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def unitSection (e:Fin n→ℕ):Set (Vec n):={z|radialMass e z=1}
theorem mass_zero (e:Fin n→ℕ)(ep:∀i,0<e i):radialMass e 0=0:=by
  simp [radialMass,ne_of_gt (ep _)]
theorem section_nonzero (e:Fin n→ℕ)(ep:∀i,0<e i){z:Vec n}(hz:z∈unitSection e):z≠0:=by
  rintro rfl;exact zero_ne_one ((mass_zero e ep).symm.trans hz)
theorem section_compact (e:Fin n→ℕ)(ep:∀i,0<e i):IsCompact (unitSection e):=by
  apply (isCompact_closedBall (0:Vec n) 1).of_isClosed_subset (isClosed_eq (radial_mass_smooth e).continuous continuous_const)
  intro z hz;rw [mem_closedBall,dist_zero_right];apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
  have bd:=Finset.single_le_sum (f:=fun i=>‖z i^e i‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  change ‖z i^e i‖^2≤radialMass e z at bd
  rw [show radialMass e z=1 from hz,norm_pow] at bd
  by_contra! lt;have h:=one_lt_pow₀ lt (ep i).ne';nlinarith
theorem scale_exp_nonzero (w:Fin n→ℕ)(t:ℝ){z:Vec n}(nz:z≠0):weightScale w (Real.exp t:ℂ) z≠0:=by
  intro eq;apply nz;ext i;have h:=congrFun eq i
  change ((Real.exp t:ℂ)^w i)*z i=0 at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
theorem scale_exp_add (w:Fin n→ℕ)(s t:ℝ)(x:Vec n):
    weightScale w (Real.exp s:ℂ) (weightScale w (Real.exp t:ℂ) x)=weightScale w (Real.exp (s+t):ℂ) x:=by
  ext i;simp [weightScale,Real.exp_add,mul_pow,mul_assoc]
theorem normalize_section (w e:Fin n→ℕ)(L:ℕ)(lp:0<L)(deg:∀i,w i*e i=L){x:Vec n}(nz:x≠0):
    ∃t:ℝ,weightScale w (Real.exp t:ℂ) x∈unitSection e:=by
  let m:=radialMass e x
  have mp:0<m:=radial_mass_pos _ nz
  let t:= -Real.log m/(2*(L:ℝ))
  refine ⟨t,?_⟩
  change radialMass e (weightScale w (Real.exp t:ℂ) x)=1
  rw [radial_mass_scale w e L deg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_nat_mul,←Real.exp_nat_mul]
  change Real.exp ((2:ℝ)*(L*t))*m=1
  have ln:(L:ℝ)≠0:=by exact_mod_cast lp.ne'
  rw [show 2*((L:ℝ)*t)= -Real.log m by dsimp [t];field_simp,Real.exp_neg,Real.exp_log mp,inv_mul_cancel₀ mp.ne']
/-- For any continuously homogeneous logarithmic radius, every compact range
of radius lives in a genuinely compact spatial annulus away from zero. -/
theorem spatial_shell (w e:Fin n→ℕ)(L:ℕ)(lp:0<L)(deg:∀i,w i*e i=L)
    (s:Vec n→ℝ)(a:ℝ)(ap:0<a)(sc:∀z≠0,ContinuousAt s z)
    (scale:∀z≠0,∀t:ℝ,s (weightScale w (Real.exp t:ℂ) z)=a*t+s z)
    {I:Set ℝ}(ic:IsCompact I):
    ∃K:Set (Vec n),IsCompact K ∧ (∀z∈K,z≠0) ∧ ∀z≠0,s z∈I→z∈K:=by
  have ep(i):0<e i:=by by_contra! h;have hz:e i=0:=Nat.eq_zero_of_le_zero h;have hg:=deg i;simp [hz] at hg;omega
  let N:=unitSection e
  let Z:=fun (q:ℝ×Vec n)=>weightScale w (Real.exp ((q.1-s q.2)/a):ℂ) q.2
  have ct:ContinuousOn Z (I×ˢN):=by
    intro q hq;apply ContinuousAt.continuousWithinAt;apply continuousAt_pi.mpr;intro i
    have sv:ContinuousAt (fun v:ℝ×Vec n=>s v.2) q:=(sc _ (section_nonzero e ep hq.2)).comp continuous_snd.continuousAt
    have av:ContinuousAt (fun v:ℝ×Vec n=>(v.1-s v.2)/a) q:=(continuous_fst.continuousAt.sub sv).div_const _
    exact ((Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp av)).pow _).mul ((continuous_apply i).continuousAt.comp continuous_snd.continuousAt)
  refine ⟨Z '' (I×ˢN),(ic.prod (section_compact e ep)).image_of_continuousOn ct,?_,?_⟩
  · rintro _ ⟨⟨r,z⟩,hz,rfl⟩;exact scale_exp_nonzero w _ (section_nonzero e ep hz.2)
  · intro x nz xi;obtain ⟨t,ht⟩:=normalize_section w e L lp deg nz
    refine ⟨(s x,weightScale w (Real.exp t:ℂ) x),⟨xi,ht⟩,?_⟩
    change weightScale w (Real.exp ((s x-s (weightScale w (Real.exp t:ℂ) x))/a):ℂ) _=x
    rw [scale x nz t,scale_exp_add,show (s x-(a*t+s x))/a+t=0 by field_simp;ring,Real.exp_zero,Complex.ofReal_one]
    ext i;simp [weightScale]
end EAC.ResultI.Weighted15.Shell16
end
