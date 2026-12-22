module
public import WeightedLogFlux16
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Metric Real ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
/-- Genuine local integrability, including the logarithmic pole. -/
theorem logFlux_integrable {χ:ℂ→ℝ}(sc:ContDiff ℝ 1 χ)(supp:HasCompactSupport χ):
    Integrable (logFlux χ) :=by
  have nz {h:ℂ→ℝ}(sh:ContDiff ℝ 1 h)(hs:HasCompactSupport h)(n:h 0≠0):Integrable (logFlux h):=by
    by_contra bad;have eq:=logarithmic_flux sh hs
    rw [integral_undef bad] at eq
    exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) pi_pos.ne')) n) eq.symm
  by_cases g:χ 0≠0
  · exact nz sc supp g
  push Not at g
  let b:ContDiffBump (0:ℂ):=⟨1,2,by norm_num,by norm_num⟩
  have b0:b 0=1:=b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have ib:=nz (h:=fun z=>b z) b.contDiff b.hasCompactSupport (b0.trans_ne one_ne_zero)
  have ip:=nz (sc.add b.contDiff) (supp.add b.hasCompactSupport) (by simp [g,b0])
  apply (ip.sub ib).congr
  filter_upwards with z
  have d:=((sc.differentiable one_ne_zero z).hasFDerivAt.add (b.contDiff.differentiable (n:=1) one_ne_zero z).hasFDerivAt).fderiv
  change (fderiv ℝ (χ + (b:ℂ→ℝ)) z z)/‖z‖^2 - (fderiv ℝ (b:ℂ→ℝ) z z)/‖z‖^2 = (fderiv ℝ χ z z)/‖z‖^2
  rw [d,add_apply]
  ring

def pointFlux (χ:ℂ→ℝ)(a z:ℂ):ℝ:=fderiv ℝ χ z (z-a)/‖z-a‖^2

theorem pointFlux_law {χ:ℂ→ℝ}(sc:ContDiff ℝ 1 χ)(supp:HasCompactSupport χ)(a:ℂ):
    Integrable (pointFlux χ a) ∧ (∫z,pointFlux χ a z)=-(2*π)*χ a:=by
  let k:ℂ→ℝ:=fun z=>χ (z+a)
  have ss:HasCompactSupport k:=supp.comp_homeomorph (Homeomorph.addRight a)
  have sk:ContDiff ℝ 1 k:=sc.comp (contDiff_id.add contDiff_const)
  have eq:∀z, pointFlux χ a (z+a)=logFlux k z:=by intro z;simp [k,logFlux,pointFlux,fderiv_comp_add_right]
  constructor
  · have ii:=logFlux_integrable sk ss
    have ip:Integrable (fun z=>pointFlux χ a (z+a)):=by simpa only [eq] using ii
    exact (measurePreserving_add_right volume a).integrable_comp_emb (Homeomorph.addRight a).measurableEmbedding |>.mp ip
  · rw [←integral_add_right_eq_self (pointFlux χ a) a]
    simp_rw [eq];simpa [k] using logarithmic_flux sk ss
end EAC.ResultI.Weighted15.Divisor16
end
