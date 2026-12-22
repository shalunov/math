module
public import StrictConeFrameScale16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Cone
variable {n e:ℕ} {S:Set (Vec n)} {π:Vec n→L[ℂ]Vec e}
theorem real_as_complex (a:ℝ)(u:Vec n):a • u=(a:ℂ) • u:=by ext i <;> simp [Complex.real_smul]
theorem complex_dim :finrank ℝ (Vec n)=2*n:=by
  change finrank ℝ (Fin n→ℂ)=_
  rw [finrank_pi_fintype];simp [Complex.finrank_real_complex,Nat.mul_comm]
theorem lintegral_dilate (φ:Vec e→ℝ≥0∞){a:ℝ}(ap:0<a):
   (∫⁻x,φ x)=ENNReal.ofReal (a^(2*e))*(∫⁻u,φ ((a:ℂ) • u)):=by
  let H:Vec e ≃ᵐ Vec e:=(Homeomorph.smul (Units.mk0 a ap.ne')).toMeasurableEquiv
  have hd(u:Vec e):H u=(a:ℂ) • u:=real_as_complex a u
  have ee:=lintegral_map_equiv (μ:=(volume:Measure (Vec e))) φ H
  have mp:(volume:Measure (Vec e)).map H= ENNReal.ofReal (a^(2*e))⁻¹ • volume:=by
    rw [show (H:Vec e→Vec e)=(fun u=>a • u) from rfl,Measure.map_addHaar_smul _ ap.ne',complex_dim,abs_of_pos (by positivity)]
  rw [mp,lintegral_smul_measure] at ee
  simp only [smul_eq_mul,hd] at ee
  rw [←ee,←mul_assoc,←ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (pow_ne_zero _ ap.ne'),ENNReal.ofReal_one,one_mul]

theorem measure_covariance (cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S)(a:ℝ)(ap:0<a)(B:TraceBank S π)
    (F G:(Vec e→Vec n)→Vec e→ℝ≥0∞)(c:ℝ≥0∞)(fin:c≠⊤)
    (fl:∀x f g,f=ᶠ[𝓝 x]g→F f x=F g x)(gl:∀x f g,f=ᶠ[𝓝 x]g→G f x=G g x)
    (fm:∀i j,AEMeasurable (F (B.g i j)) (volume.restrict (B.part i)))
    (gm:∀i j,AEMeasurable (G (B.g i j)) (volume.restrict (B.part i)))
    (tr:∀x g,AnalyticAt ℂ g x→F (rescale (a:ℂ) g) ((a:ℂ) • x)=c*G g x):
    B.graphMeasure F=(ENNReal.ofReal (a^(2*e))*c) • (B.graphMeasure G).map (fun x=>(a:ℂ) • x):=by
  let T:=fun x:Vec n=>(a:ℂ) • x
  have tm:Measurable T:=((continuous_id (X:=Vec n)).const_smul (a:ℂ)).measurable
  ext K mk
  have az:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply tm mk,B.graphMeasure_canonical _ fl fm _ mk,
    B.graphMeasure_canonical _ gl gm _ (tm mk),lintegral_dilate _ ap]
  have fml (x)(f g:Vec e→Vec n)(eq:f=ᶠ[𝓝 x]g):mask K F f x=mask K F g x:=by unfold mask;rw [eq.self_of_nhds,fl _ _ _ eq]
  have gml (x)(f g:Vec e→Vec n)(eq:f=ᶠ[𝓝 x]g):mask (T ⁻¹' K) G f x=mask (T ⁻¹' K) G g x:=by unfold mask;rw [eq.self_of_nhds,gl _ _ _ eq]
  have cov (x):frameTrace S π (mask K F) ((a:ℂ) • x)=c*frameTrace S π (mask (T ⁻¹' K) G) x:=by
    apply trace_rescale cone _ az _ _ _ fml gml _ x
    intro u g an;unfold mask;rw [at_scale az,tr _ _ an]
    by_cases h:T (g u)∈K
    · exact (if_pos h).trans ((congrArg (fun x=>c*x) (if_pos h)).symm)
    · rw [if_neg h,if_neg (show g u∉T ⁻¹' K from h),mul_zero]
  simp_rw [cov];rw [lintegral_const_mul' _ _ fin,mul_assoc]
end EAC.ResultI.Weighted15.Cone
end
