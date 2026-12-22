module
public import WeightedMovingFluxTube16
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem ramp_jet_norm {g:Plane→ℂ}{q:Plane}(ag:AnalyticAt ℂ g q)(nz:g q≠0){c:ℝ}(cp:0<c)(d:ℝ):
    ‖fderiv ℝ (logRamp c d∘g) q‖≤c*(‖g q‖⁻¹*‖fderiv ℂ g q‖):=by
  let l:=fun x=>Real.log ‖g x‖
  have hg:=ag.differentiableAt
  have cc:(fderiv ℝ g q)=(fderiv ℂ g q).restrictScalars ℝ:=(hg.hasFDerivAt.restrictScalars ℝ).fderiv
  have norm0:DifferentiableAt ℝ (fun z:ℂ=>‖z‖) (g q):=differentiableAt_id.norm ℝ nz
  have norm1:‖fderiv ℝ (fun z:ℂ=>‖z‖) (g q)‖≤1:=by simpa only [NNReal.coe_one] using (norm_fderiv_le_of_lipschitz ℝ (x₀:=g q) (lipschitzWith_one_norm (E:=ℂ)))
  have h1:=norm0.hasFDerivAt.comp q (hg.restrictScalars ℝ).hasFDerivAt
  have h2:HasFDerivAt l (‖g q‖⁻¹ • (fderiv ℝ (fun z:ℂ=>‖z‖) (g q)).comp (fderiv ℝ g q)) q:=by
    simpa only [l,Function.comp_def] using (Real.hasDerivAt_log (norm_ne_zero_iff.mpr nz)).comp_hasFDerivAt q h1
  have h3:=((h2.const_mul c).add_const d)
  have h4:=(ramp_der _).comp_hasFDerivAt q h3
  have eq:logRamp c d∘g =ᶠ[𝓝 q] (fun x=>ramp (c*l x+d)):=by
    filter_upwards [ag.continuousAt.eventually_ne nz] with x h;simp [logRamp,h,l]
  rw [eq.fderiv_eq];change ‖fderiv ℝ (ramp ∘ fun x=>c*l x+d) q‖≤_;rw [h4.fderiv];simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _),abs_of_pos cp,abs_inv,abs_of_nonneg (norm_nonneg _)]
  have bd:=ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (fun z:ℂ=>‖z‖) (g q)) (fderiv ℝ g q)
  rw [cc,ContinuousLinearMap.norm_restrictScalars] at bd
  refine (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans ?_
  gcongr
  rw [cc];exact bd.trans (by simpa using mul_le_mul_of_nonneg_right norm1 (norm_nonneg (fderiv ℂ g q)))
theorem gate_jet_norm {g:Plane→ℂ}{q:Plane}(ag:AnalyticAt ℂ g q)(nz:g q≠0){c:ℝ}(cp:0<c):
    ‖fderiv ℝ (asGate c g) q‖≤2*c*(‖g q‖⁻¹*‖fderiv ℂ g q‖):=by
  have sm(d:ℝ):DifferentiableAt ℝ (logRamp c d∘g) q:=((smooth_logRamp cp d).differentiable (by decide) _).comp q (ag.differentiableAt.restrictScalars ℝ)
  change ‖fderiv ℝ (fun x=>(logRamp c 4∘g) x-(logRamp c 3∘g) x) q‖≤_
  rw [fderiv_fun_sub (sm 4) (sm 3)];refine (norm_sub_le ..).trans ?_
  linarith [ramp_jet_norm ag nz cp 4,ramp_jet_norm ag nz cp 3]
theorem true_jet_ceiling {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ):
    ∃k:ℝ,1≤k ∧∀{g:Plane→ℂ}{q:Plane}{r h m c:ℝ},0<r→0<c→AnalyticOnNhd ℂ g (ball q r)→
    (∀p∈ball q r,‖g p‖≤Real.exp h)→Real.exp (-m)≤‖g q‖→
    ‖fderiv ℝ (badCut χ c g) q‖≤k+k*(2*c)*(Real.exp m*(2*Real.exp h/r)):=by
  obtain ⟨a,ba⟩:=(hc.fderiv ℝ).exists_bound_of_continuous (sc.continuous_fderiv (by decide))
  obtain ⟨b,bb⟩:=hc.exists_bound_of_continuous sc.continuous
  let k:=max 1 (max a b)
  have kp:1≤k:=le_max_left ..;have k0:=zero_le_one.trans kp
  refine ⟨k,kp,?_⟩;intro g q r h m c rp cp ag up lo
  have qa:q∈ball q r:=mem_ball_self rp;have gq:=ag q qa
  have nz:g q≠0:=norm_pos_iff.mp ((Real.exp_pos _).trans_le lo)
  have maps:MapsTo g (ball q r) (closedBall (g q) (2*Real.exp h)):=by
    intro p pm;rw [mem_closedBall,dist_eq_norm];exact (norm_sub_le ..).trans (by linarith [up p pm,up q qa])
  have dg:=Complex.norm_fderiv_le_div_of_mapsTo_ball ag.differentiableOn maps rp
  have iv:‖g q‖⁻¹≤Real.exp m:=by rw [Real.exp_neg] at lo;simpa using inv_le_inv₀ (norm_pos_iff.mpr nz) (inv_pos.mpr (Real.exp_pos m)) |>.mpr lo
  have jet:=gate_jet_norm gq nz cp
  have de:‖fderiv ℝ (asGate c g) q‖≤2*c*(Real.exp m*(2*Real.exp h/r)):=jet.trans (by gcongr)
  have u2:=(gate_sm cp gq).differentiableAt (by decide)
  have w:DifferentiableAt ℝ (fun x=>1-asGate c g x) q:=(differentiableAt_const (1:ℝ)).sub u2
  change ‖fderiv ℝ (fun x=>χ x*(1-asGate c g x)) q‖≤_
  rw [fderiv_fun_mul (sc.differentiable (by decide) q) w]
  refine (norm_add_le ..).trans ?_
  have wD:‖fderiv ℝ (fun x=>1-asGate c g x) q‖=‖fderiv ℝ (asGate c g) q‖:=by rw [fderiv_fun_sub (differentiableAt_const _) u2];simp
  simp only [norm_smul,Real.norm_eq_abs,wD]
  have m0:|1-asGate c g q|≤1:=by rw [abs_of_nonneg (sub_nonneg.mpr (gate_values cp g q).2.1)];linarith [(gate_values cp g q).1]
  have ch:|χ q|≤k:=(bb q).trans ((le_max_right ..).trans (le_max_right ..))
  have dk:‖fderiv ℝ χ q‖≤k:=(ba q).trans ((le_max_left ..).trans (le_max_right ..))
  calc _≤k*(2*c*(Real.exp m*(2*Real.exp h/r)))+1*k:=by gcongr
       _=_:=by ring
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
