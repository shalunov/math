module
public import WeightedProjectionMeasure16
public import WeightedPhysicalMultiplicityMask16
@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
def projectedRead {F:Plane→ℂ}{S:Set Plane}(B:PatchBank F S)(c:ℂ)(χ:Plane→ℝ):ℝ:=
    ∫x,χ (B.point x)*‖read c (B.vel x)‖^2 ∂B.paramVolume
def countedTest (c:ℂ)(F:Plane→ℂ)(χ:Plane→ℝ):ℝ≥0∞:=
    ∫⁻z,fullTestedMass (equation (shear c) z) F (fun x=>ENNReal.ofReal (χ x))
theorem compare_reduced {U W:Set Plane}{F:Plane→ℂ}(op:IsOpen U)(af:AnalyticOnNhd ℂ F U)(ac:∀p∈U,¬F=ᶠ[𝓝 p]0)
    (B:PatchBank F (regularCurve F U))(c:ℂ)(χ:Plane→ℝ)(cm:Measurable χ)(nn:∀p,0≤χ p)(su:tsupport χ⊆U)(sw:tsupport χ⊆W)
    {K:ℝ}(kp:0≤K)(cb:∀p,χ p≤K)(E:Set Plane)(rank:∀p∈U,F p=0→p∉E→fderiv ℂ F p≠0)
    (finite:countedTest c F χ≠⊤)(dep:pencilMass c F (W∩E)≠⊤):
    Integrable (fun x=>χ (B.point x)*‖read c (B.vel x)‖^2) B.paramVolume ∧
    0≤(countedTest c F χ).toReal-projectedRead B c χ ∧
    (countedTest c F χ).toReal-projectedRead B c χ≤K*(pencilMass c F (W∩E)).toReal:=by
  let g:=fun p=>ENNReal.ofReal (χ p)
  have gs:support g⊆U:=fun p b=>su (subset_tsupport _ fun z=>b (by simp [g,z]))
  have es:support (E.indicator g)⊆U:=by intro p hp;apply gs;by_contra z;exact hp (by by_cases pm:p∈E <;>simp_all)
  obtain ⟨low,hi⟩:=reduced_order_comparison op af (fun p m _=>ac p m) B (shear c) (ENNReal.measurable_ofReal.comp cm) E rank
  change (∫⁻x,g x ∂B.densityMeasure (fun _ v=>‖read c v‖^2))≤projectedTotal F (shear c) U g at low
  change projectedTotal F (shear c) U g≤(∫⁻x,g x ∂B.densityMeasure (fun _ v=>‖read c v‖^2))+projectedTotal F (shear c) U (E.indicator g) at hi
  rw [←full_count_projection (shear c) op af gs] at low hi
  rw [←full_count_projection (shear c) op af es] at hi
  have meas:=B.tested_direction c χ cm nn
  change (∫⁻x,g x ∂B.densityMeasure (fun _ v=>‖read c v‖^2))=_ at meas
  rw [meas] at low hi
  let h:=fun x=>χ (B.point x)*‖read c (B.vel x)‖^2
  have hn(x):0≤h x:=mul_nonneg (nn _) (sq_nonneg _)
  have hm:AEStronglyMeasurable h B.paramVolume:=B.meas_physical (L:=fun q v=>χ q*‖read c v‖^2) ((cm.comp measurable_fst).mul ((((readProjection (shear c)).continuous.comp continuous_snd).norm.pow 2).measurable))
  have int:Integrable h B.paramVolume:=by
    refine ⟨hm,?_⟩;rw [hasFiniteIntegral_iff_enorm]
    have vals(x):‖h x‖ₑ=ENNReal.ofReal (h x):=by rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hn x)]
    simpa only [vals,h] using low.trans_lt (lt_top_iff_ne_top.mpr finite)
  let D:=pencilMass c F (W∩E)
  have mask:(∫⁻z,fullTestedMass (equation (shear c) z) F (E.indicator g))≤ENNReal.ofReal K*D:=by
    dsimp only [D,pencilMass]
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono;intro z;unfold fullTestedMass
    dsimp only
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum;intro p
    rw [←mul_assoc];apply mul_le_mul_left
    by_cases ep:p∈E
    · rw [indicator_of_mem ep]
      by_cases active:p∈tsupport χ
      · rw [indicator_of_mem (show p∈W∩E from ⟨sw active,ep⟩),mul_one];exact ENNReal.ofReal_le_ofReal (cb p)
      · simp [g,image_eq_zero_of_notMem_tsupport active]
    · rw [indicator_of_notMem ep];exact bot_le
  have iw:(∫⁻x,ENNReal.ofReal (h x) ∂B.paramVolume).toReal=projectedRead B c χ:=by
    rw [←ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ hn),ENNReal.toReal_ofReal (integral_nonneg hn)];rfl
  change (∫⁻x,ENNReal.ofReal (h x) ∂B.paramVolume)≤countedTest c F χ at low
  have cost:=hi.trans (add_le_add le_rfl mask)
  have fin:=ne_top_of_le_ne_top finite low
  have lim:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,ENNReal.mul_ne_top ENNReal.ofReal_ne_top dep⟩) cost
  rw [ENNReal.toReal_add fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top dep),ENNReal.toReal_mul,ENNReal.toReal_ofReal kp] at lim
  exact ⟨int,sub_nonneg.mpr (iw ▸ ENNReal.toReal_mono finite low),by rw [←iw];exact sub_le_iff_le_add'.mpr lim⟩
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
