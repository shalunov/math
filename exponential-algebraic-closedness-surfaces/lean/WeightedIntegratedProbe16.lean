module
public import WeightedProbeFlux16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
def projectedFlux (p:Plane)(χ:Plane→ℝ)(φ:ℂ→Plane)(l z:ℂ):ℝ≥0∞:=
  ENNReal.ofReal |testFlux (χ ∘ φ) (pencil p l ∘ φ) z|
theorem flux_swap (p:Plane){χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ){φ:ℂ→Plane}{S:Set ℂ}
    (ms:MeasurableSet S)(an:AnalyticOnNhd ℂ φ S):
    (∫⁻l in ball (0:ℂ) 1,∫⁻z in S,projectedFlux p χ φ l z)=
    ∫⁻z in S,∫⁻l in ball (0:ℂ) 1,projectedFlux p χ φ l z:=by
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
  calc
    _=∫⁻l in ball (0:ℂ) 1,∫⁻z in S,H l z:=by
      apply lintegral_congr;intro l;apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict ms] with z hz using (exactAt l z hz).symm
    _=_:=lintegral_lintegral_swap mh.aemeasurable
    _=_:=by
      apply lintegral_congr_ae;filter_upwards [self_mem_ae_restrict ms] with z hz
      exact lintegral_congr (fun l=>exactAt l z hz)
def chartArea (p:Plane)(r:ℝ)(φ:ℂ→Plane)(S:Set ℂ):ℝ≥0∞:=
  ∫⁻z in S,(closedBall p r).indicator (fun _=>ENNReal.ofReal ((speed φ z)^2)) (φ z)
theorem integrated_probe:
    ∃K:ℝ≥0∞,K≠⊤ ∧ ∀(p:Plane){r:ℝ},0<r→∀{φ:ℂ→Plane}{S:Set ℂ},MeasurableSet S→AnalyticOnNhd ℂ φ S→
      ENNReal.ofReal (r^2)*(∫⁻l in ball (0:ℂ) 1,∫⁻z in S,projectedFlux p (probe p r) φ l z)≤K*chartArea p r φ S:=by
  obtain ⟨K,fin,h⟩:=average_probe_flux
  refine ⟨K,fin,?_⟩
  intro p r rp φ S m an
  rw [flux_swap p (probe_smooth p r) m an,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,chartArea,
      ←lintegral_const_mul' _ _ fin]
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict m] with z hz using h p rp (an z hz).differentiableAt
end EAC.ResultI.Weighted15.Divisor16
end
