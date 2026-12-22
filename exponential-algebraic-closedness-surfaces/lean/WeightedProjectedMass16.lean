module
public import WeightedIntegratedProbe16
public import WeightedProbePay16
public import WeightedIntrinsicOrder16
public import WeightedLocalFullTest16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
theorem projected_meas (p:Plane){χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ){φ:ℂ→Plane}{S:Set ℂ}
    (ms:MeasurableSet S)(an:AnalyticOnNhd ℂ φ S):Measurable (fun l:ℂ=>∫⁻z in S,projectedFlux p χ φ l z):=by
  let q:=S.indicator φ
  let u:=S.indicator (deriv φ)
  have mq:Measurable q:=an.continuousOn.measurable_piecewise continuousOn_const ms
  have mu:Measurable u:=an.deriv.continuousOn.measurable_piecewise continuousOn_const ms
  let V(l z:ℂ):Plane:=(conj (((u z).1 + l*(u z).2)/pencil p l (q z))) • u z
  have mv:Measurable (uncurry V):=by
    dsimp only [V,uncurry,pencil]
    fun_prop (disch:=first | assumption)
  let H(l z:ℂ):ℝ≥0∞:=ENNReal.ofReal |fderiv ℝ χ (q z) (V l z)|
  have mh:Measurable (uncurry H):=by
    have d:Measurable (fun t:ℂ × ℂ=>fderiv ℝ χ (q t.2)):=((sc.continuous_fderiv (by norm_num)).measurable.comp (mq.comp measurable_snd))
    have ev:Continuous (fun t:(Plane→L[ℝ]ℝ)×Plane=>t.1 t.2):=continuous_fst.clm_apply continuous_snd
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (ev.measurable.comp (d.prodMk mv)))
  have exactAt(l z:ℂ)(m:z∈S):H l z=projectedFlux p χ φ l z:=by
    have a:=(an z m).differentiableAt
    simp only [H,V,u,q,indicator_of_mem m,projectedFlux,testFlux,logDeriv_apply,pencil_deriv p l a,
      fderiv_comp z (sc.differentiable (by norm_num) (φ z)) (a.restrictScalars ℝ),
      ContinuousLinearMap.comp_apply,real_speed φ a,comp_apply]
  have m:Measurable (fun l:ℂ=>∫⁻z in S,H l z):=mh.lintegral_prod_right'
  convert m using 1;funext l;apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict ms] with z hz using (exactAt l z hz).symm
theorem pencil_an (p:Plane)(l:ℂ)(q:Plane):AnalyticAt ℂ (pencil p l) q:=
  (analyticAt_fst.sub analyticAt_const).add (analyticAt_const.mul (analyticAt_snd.sub analyticAt_const))
theorem ae_full_pencil {F:Plane→ℂ}{p:Plane}(A:FullPointNormalization F p):
    ∀ᵐl:ℂ,1≤fullMass F (pencil p l) p:=by
  let i:Fin A.atlas.size:=⟨0,A.atlas.nonempty⟩
  let R:=Real.exp (A.atlas.h / (A.atlas.e i:ℝ))
  have rp:0<R:=Real.exp_pos _
  have an:AnalyticOnNhd ℂ (A.branch i) (closedBall 0 (R/2)):= (A.analytic_br i).mono (closedBall_subset_ball (half_lt_self rp))
  let w:ℂ:=((R/2:ℝ):ℂ)
  have wm:w∈closedBall 0 (R/2):=by rw [mem_closedBall,dist_zero_right];simp [w,abs_of_pos rp]
  have wn:A.branch i w≠p:=A.br_ne i (by simp [w,ne_of_gt rp])
  have cm:0∈closedBall (0:ℂ) (R/2):=mem_closedBall_self (half_pos rp).le
  filter_upwards [ae_pencil_disc an wm wn] with l h
  have a:AnalyticAt ℂ (pencil p l∘A.branch i) 0:=(pencil_an ..).comp (an 0 cm)
  have n:=h 0 cm;rw [a.meromorphicOrderAt_eq] at n
  have m:analyticOrderAt (pencil p l∘A.branch i) 0≠0:=(a.analyticOrderAt_ne_zero).mpr (by simp [comp_apply,A.br0,pencil])
  have pos:1≤(analyticOrderAt (pencil p l∘A.branch i) 0).toNat:=by
    cases e:analyticOrderAt (pencil p l∘A.branch i) 0 <;> simp_all <;> omega
  rw [fullMass_eq A (pencil_an p l p)]
  exact pos.trans (Finset.single_le_sum (f:=fun j:Fin A.atlas.size=>(analyticOrderAt (pencil p l∘A.branch j) 0).toNat) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i))
end EAC.ResultI.Weighted15.Divisor16
end
