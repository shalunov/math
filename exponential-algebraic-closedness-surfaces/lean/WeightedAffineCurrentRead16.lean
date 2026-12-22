module
public import WeightedAffineSigned16
public import WeightedFirstCurrentError16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem paid_read {Z:Type*}[MeasurableSpace Z]{μ:Measure Z}{F:Z→ℝ≥0∞}(fm:AEMeasurable F μ)(ft:∀ᵐz ∂μ,F z<⊤)
    {h:Z→ℝ}(hi:Integrable h μ){c:ℝ}(cp:0<c){b:ℝ}
    (paid:(∫⁻z,ENNReal.ofReal |c*(F z).toReal-h z| ∂μ)≤ENNReal.ofReal b):
    (∫⁻z,F z ∂μ)≠⊤ ∧ |c*(∫⁻z,F z ∂μ).toReal-∫z,h z ∂μ|≤max b 0:=by
  let d:=fun z=>c*(F z).toReal-h z
  have di:Integrable d μ:=⟨(aemeasurable_const.mul fm.ennreal_toReal).aestronglyMeasurable.sub hi.aestronglyMeasurable,
    by simpa only [hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs,d] using (paid.trans_lt ENNReal.ofReal_lt_top)⟩
  have fi:Integrable (fun z=>(F z).toReal) μ:=((di.add hi).const_mul c⁻¹).congr (ae_of_all _ fun z=>by dsimp [d];field_simp;ring)
  have eq:(∫⁻z,F z ∂μ)=∫⁻z,‖(F z).toReal‖ₑ ∂μ:=by apply lintegral_congr_ae; filter_upwards [ft] with z m;rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal m.ne]
  refine ⟨eq ▸ fi.hasFiniteIntegral.ne,?_⟩
  have e:(∫z,d z ∂μ)=c*(∫⁻z,F z ∂μ).toReal-∫z,h z ∂μ:=by
    rw [show d=fun z=>c*(F z).toReal-h z from rfl,integral_sub (fi.const_mul c) hi,integral_const_mul,integral_toReal fm ft]
  have l:ENNReal.ofReal |∫z,d z ∂μ|≤ENNReal.ofReal b:=by
    refine (ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) d)).trans ?_
    rwa [ofReal_integral_eq_lintegral_ofReal di.abs (ae_of_all _ fun _=>abs_nonneg _)]
  have z:=ENNReal.toReal_mono ENNReal.ofReal_ne_top l
  rwa [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal',e] at z
theorem true_read (e:Frame){U:Set Plane}(op:IsOpen U)(B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U))
    {G:Plane→ℂ}(ag:AnalyticOnNhd ℂ G U)(ng:∀p∈U,G p=0→¬G=ᶠ[𝓝 p]0)
    (χ H:Plane→ℝ)(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀q,0≤χ q)(su:tsupport χ⊆U)
    (hm:Measurable H)(hi:IntegrableOn (fun p=>H p*curveLevi χ p (e (0,1))) U){D:ℝ}(dp:0<D){a:ℝ}
    (paid:(∫⁻z,ENNReal.ofReal |error e B G χ H D z|)≤ENNReal.ofReal a):
    let M:=∫⁻z,fullTestedMass (equation e z) G (fun x=>ENNReal.ofReal (χ x))
    M≠⊤ ∧ |(2*Real.pi)*M.toReal/D-frameJac e*(∫p in U,H p*curveLevi χ p (e (0,1)))|≤max a 0:=by
  intro M
  let L:SurfaceDensity:=fun p v=>H p*curveLevi χ p v
  have m:=signed_density e op B L (mul_weight (levi_weight χ) H) ((hm.comp measurable_fst).mul (levi_meas sc)) hi
  have fm:=full_test_meas e op ag ng ((ENNReal.measurable_ofReal.comp sc.continuous.measurable)) (fun p hp=>su (subset_tsupport _ (fun h=>hp (by simp [h]))))
  have ft(z):fullTestedMass (equation e z) G (fun x=>ENNReal.ofReal (χ x))<⊤:=lt_top_iff_ne_top.mpr
    (global_physical_pl op (fun p _=>analytic e z p) ag (fun p _ _=>aff_non e z p) (B z) sc nn hc su).2.2
  let m0:=fun z=>fullTestedMass (equation e z) G (fun x=>ENNReal.ofReal (χ x))
  let h:=fun z=>∫x,(B z).readL L x ∂(B z).paramVolume
  have fee:(∫⁻z,ENNReal.ofReal |(2*Real.pi/D)*(m0 z).toReal-h z|)≤ENNReal.ofReal a:=by
    simpa only [error,div_mul_eq_mul_div,m0,h,L,PatchBank.readL] using paid
  obtain ⟨fin,z⟩:=paid_read fm (ae_of_all _ ft) m.1 (div_pos (by positivity) dp) fee
  refine ⟨fin,?_⟩
  rw [m.2] at z
  simpa only [div_mul_eq_mul_div, M,m0,L,Function.comp_def] using z
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
