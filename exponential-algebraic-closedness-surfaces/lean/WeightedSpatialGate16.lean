module
public import WeightedOldGateCost16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem gate_sm {c:ℝ}(cp:0<c){g:Plane→ℂ}{q:Plane}(ag:AnalyticAt ℂ g q):ContDiffAt ℝ 2 (asGate c g) q:=by
  have a(d:ℝ):ContDiffAt ℝ 2 (logRamp c d∘g) q:=((smooth_logRamp cp d).of_le (by decide)).contDiffAt.comp q ((ag.contDiffAt (n:=2)).restrict_scalars ℝ)
  exact (a 4).sub (a 3)
def badCut (χ:Plane→ℝ)(c:ℝ)(g:Plane→ℂ)(q:Plane):ℝ:=χ q*(1-asGate c g q)
theorem bad_cutoff {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀q,0≤χ q){U:Set Plane}
    (su:tsupport χ⊆U){g:Plane→ℂ}(ag:AnalyticOnNhd ℂ g U){c:ℝ}(cp:0<c):
    ContDiff ℝ 2 (badCut χ c g) ∧HasCompactSupport (badCut χ c g)∧tsupport (badCut χ c g)⊆tsupport χ ∧
    (∀q,0≤badCut χ c g q)∧(∀q,‖g q‖≤Real.exp (-4/c)→badCut χ c g q=χ q):=by
  have sub:tsupport (badCut χ c g)⊆tsupport χ:=tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.mul_right,sub,(fun q=>mul_nonneg (nn q) (sub_nonneg.mpr (gate_values cp g q).2.1)),?_⟩
  · intro p;by_cases m:p∈tsupport χ
    · exact sc.contDiffAt.mul (contDiffAt_const.sub (gate_sm cp (ag p (su m))))
    · exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun h=>m (sub h)))
  · intro q deep;simp [badCut,(gate_values cp g q).2.2.1 deep]
theorem spatial_gate {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀q,0≤χ q):
    ∃k:ℝ,0≤k ∧∀{U:Set Plane}{g:Plane→ℂ},AnalyticOnNhd ℂ g U→tsupport χ⊆U→∀c>0,∀η>0,
    ∀q∈U,∀v:Plane,
    |curveLevi (badCut χ c g) q v|≤
      ((if ‖g q‖≤Real.exp (-2/c) then k else 0)+η)*‖v‖^2+
      χ q*|curveLevi (asGate c g) q v|+(2*k^2/η)*formEnergy (asGate c g) q v:=by
  obtain ⟨b,db⟩:=(hc.fderiv ℝ).exists_bound_of_continuous (sc.continuous_fderiv (by decide))
  obtain ⟨d,nd,bd⟩:=spatial_levi_bound sc hc
  let k:=max (max b 1) d;have k0:0≤k:=nd.trans (le_max_right ..)
  refine ⟨k,k0,?_⟩;intro U g ag su c cp η lp q qm v
  let u:=asGate c g
  have u2:ContDiffAt ℝ 2 u q:=gate_sm cp (ag q qm)
  have w2:ContDiffAt ℝ 2 (fun x=>1-u x) q:=contDiffAt_const.sub u2
  have wu:curveLevi (fun x=>1-u x) q v= -curveLevi u q v:=by
    rw [levi_sub (contDiffAt_const (c:=(1:ℝ))) u2];simp [curveLevi]
  have dw:fderiv ℝ (fun x=>1-u x) q= -fderiv ℝ u q:=by rw [fderiv_fun_sub (differentiableAt_const _) (u2.differentiableAt (by decide))];simp
  have dk:‖fderiv ℝ χ q‖≤k:=(db q).trans ((le_max_left ..).trans (le_max_left ..))
  have bil(t:Plane):|(fderiv ℝ χ q) t|≤k*‖t‖:=((fderiv ℝ χ q).le_opNorm t).trans (mul_le_mul_of_nonneg_right dk (norm_nonneg _))
  let b1:=fderiv ℝ χ q v;let b2:=fderiv ℝ χ q (I • v);let a1:=fderiv ℝ u q v;let a2:=fderiv ℝ u q (I • v)
  have amax:0≤formEnergy u q v:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have b1s:b1^2≤(k*‖v‖)^2:=sq_le_sq' (abs_le.mp (bil v)).1 (abs_le.mp (bil v)).2
  have b2ab:|b2|≤k*‖v‖:=by simpa [b2,norm_smul] using bil (I • v)
  have b2s:b2^2≤(k*‖v‖)^2:=sq_le_sq' (abs_le.mp b2ab).1 (abs_le.mp b2ab).2
  have cross:|2*(b1*a1+b2*a2)|≤η*‖v‖^2+(2*k^2/η)*formEnergy u q v:=by
    have cauch:(b1*a1+b2*a2)^2≤(b1^2+b2^2)*(a1^2+a2^2):=by nlinarith [sq_nonneg (b1*a2-b2*a1)]
    have B:(b1^2+b2^2)*(a1^2+a2^2)≤(2*(k*‖v‖)^2)*(a1^2+a2^2):=mul_le_mul_of_nonneg_right (by linarith) amax
    let x:=‖v‖^2;let y:=formEnergy u q v
    have bd':|2*(b1*a1+b2*a2)|^2≤4*(2*k^2)*x*y:=by rw [sq_abs];dsimp [x,y,formEnergy,a1,a2] at *;nlinarith
    have sq: ((η*x)+(2*k^2/η)*y)^2≥4*(2*k^2)*x*y:=by
      have z:=sq_nonneg (η*x-(2*k^2/η)*y);field_simp [lp.ne'] at z ⊢;nlinarith
    have pos:0≤η*x+(2*k^2/η)*y:=by dsimp [x,y];positivity
    exact (sq_le_sq₀ (abs_nonneg _) pos).mp (bd'.trans sq)
  have v1:(1-u q)*|curveLevi χ q v|≤(if ‖g q‖≤Real.exp (-2/c) then k else 0)*‖v‖^2:=by
    split
    · have bound:=bd q v;have ub:=gate_values cp g q
      exact (mul_le_of_le_one_left (abs_nonneg _) (by change 1-asGate c g q≤1;linarith [ub.1])).trans (bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
    · next h=>simp [u,(gate_values cp g q).2.2.2 (le_of_not_ge h)]
  change |curveLevi (fun x=>χ x*(1-u x)) q v|≤_
  rw [levi_product sc.contDiffAt w2,wu,dw]
  simp only [ContinuousLinearMap.neg_apply]
  rw [show 2*((fderiv ℝ χ q v)* -(fderiv ℝ u q v)+(fderiv ℝ χ q (I • v))* -(fderiv ℝ u q (I • v)))= -(2*(b1*a1+b2*a2)) by dsimp [a1,a2,b1,b2];ring]
  have u1:0≤1-u q:=sub_nonneg.mpr (gate_values cp g q).2.1
  have tri:=abs_add_le (χ q*(-curveLevi u q v)+(1-u q)*curveLevi χ q v) (-(2*(b1*a1+b2*a2)))
  have tri2:=abs_add_le (χ q*(-curveLevi u q v)) ((1-u q)*curveLevi χ q v)
  simp only [abs_mul,abs_neg,abs_of_nonneg (nn q),abs_of_nonneg u1] at tri2
  change _≤((if ‖g q‖≤Real.exp (-2/c) then k else 0)+η)*‖v‖^2+χ q*|curveLevi u q v|+(2*k^2/η)*formEnergy u q v
  simp only [abs_neg] at tri
  linarith
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
