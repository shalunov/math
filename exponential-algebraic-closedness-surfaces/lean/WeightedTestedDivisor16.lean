module
public import WeightedLogBank16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real ComplexConjugate
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
def testFlux (χ:ℂ→ℝ)(f:ℂ→ℂ)(z:ℂ):ℝ:=fderiv ℝ χ z (conj (logDeriv f z))
theorem pole_conj (n:ℤ)(u:ℂ):conj ((n:ℂ)/u)=((n:ℝ)/‖u‖^2) • u:=by
  rw [div_eq_mul_inv,Complex.inv_def]
  simp [Complex.normSq_eq_norm_sq,Complex.real_smul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
theorem flux_pole (χ:ℂ→ℝ)(a z:ℂ)(n:ℤ):fderiv ℝ χ z (conj ((n:ℂ)/(z-a)))=(n:ℝ)*pointFlux χ a z:=by
  rw [pole_conj,map_smul];simp [pointFlux,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
/-- One-dimensional Poincaré--Lelong in the weak divergence form required
by logarithmic truncation: a C¹ test measures all actual zeros with order. -/
theorem tested_divisor {f:ℂ→ℂ}{c:ℂ}{R:ℝ}{χ:ℂ→ℝ}
    (an:AnalyticOnNhd ℂ f (closedBall c R))
    (non:∀z∈closedBall c R,meromorphicOrderAt f z≠⊤)
    (sc:ContDiff ℝ 1 χ)(ss:HasCompactSupport χ)(inside:tsupport χ⊆ball c R):
    Integrable (testFlux χ f) ∧
      (∫z,testFlux χ f z) = -(2*π)*(∑a∈bank f c R,(orderAt f c R a:ℝ)*χ a):=by
  obtain ⟨g,ga,aeq⟩:=local_log_bank an non
  let S:=bank f c R;let d:=orderAt f c R
  let G:ℂ→ℝ:=fun z=>fderiv ℝ χ z (conj (g z))
  let H:=fun a z=>(d a:ℝ)*pointFlux χ a z
  have hg:=analytic_flux sc ss (ga.mono (inside.trans ball_subset_closedBall))
  have hi(a):Integrable (H a):=(pointFlux_law sc ss a).1.const_mul _
  have he(a):(∫z,H a z)=(d a:ℝ)*(-(2*π)*χ a):=by rw [show H a=(fun z=>(d a:ℝ)*pointFlux χ a z) from rfl,integral_const_mul,(pointFlux_law sc ss a).2]
  have eq:testFlux χ f =ᵐ[volume] fun z=>(∑a∈S,H a z) + G z:=by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp aeq] with z e
    by_cases valid:z∈tsupport χ
    · change fderiv ℝ χ z (conj (logDeriv f z))=_
      rw [e (inside valid),map_add,map_sum,map_add,map_sum]
      simp only [H,G,S,d,flux_pole]
    · have zero:=fderiv_of_notMem_tsupport ℝ valid
      simp [testFlux,H,G,pointFlux,zero]
  have hs:=integrable_finsetSum S (fun a _=>hi a)
  constructor
  · exact (hs.add hg.1).congr eq.symm
  · rw [integral_congr_ae eq,integral_add hs hg.1,integral_finsetSum _ (fun a _=>hi a),show (∫z,G z)=0 from hg.2,add_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _=>by rw [he];ring)
end EAC.ResultI.Weighted15.Divisor16
end
