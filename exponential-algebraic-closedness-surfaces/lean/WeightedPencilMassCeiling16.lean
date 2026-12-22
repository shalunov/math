module
public import WeightedPencilRemove16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem mass_ceiling (e:Frame){U T:Set Plane}(op:IsOpen U)(B:PencilBank e U){G:Plane→ℂ}(ag:AnalyticOnNhd ℂ G U)
    {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)(su:tsupport χ⊆U)(st:tsupport χ⊆T)
    (H:Plane→ℝ){b D:ℝ}(bp:0≤b)(hi:∀p∈U∩T,|H p|≤b)(dp:0<D):
    ENNReal.ofReal (2*Real.pi/D)*(∫⁻z,fullTestedMass (equation e z) G (fun p=>ENNReal.ofReal (χ p)))≤
      (∫⁻z,ENNReal.ofReal |error e B G χ H D z|)+ENNReal.ofReal b*(∫⁻z,∫⁻x,ENNReal.ofReal |curveLevi χ ((B z).point x) ((B z).vel x)| ∂(B z).paramVolume):=by
  let W:=fun z=>∫⁻x,ENNReal.ofReal |curveLevi χ ((B z).point x) ((B z).vel x)| ∂(B z).paramVolume
  let P:=fun z=>∫x,H ((B z).point x)*curveLevi χ ((B z).point x) ((B z).vel x) ∂(B z).paramVolume
  have wm:Measurable W:=(integrated_density e op B _ (abs_weight (levi_weight χ)) (continuous_abs.measurable.comp ((levi_meas sc).comp (measurable_id.prodMk measurable_const)))).1
  have bound(z):ENNReal.ofReal |P z|≤ENNReal.ofReal b*W z:=by
    rw [←Real.enorm_eq_ofReal_abs,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono_ae;filter_upwards [(B z).volume_mem] with x m
    rw [Real.enorm_eq_ofReal_abs,abs_mul,←ENNReal.ofReal_mul bp];apply ENNReal.ofReal_le_ofReal
    by_cases qs:(B z).point x∈tsupport χ
    · exact mul_le_mul_of_nonneg_right (hi _ ⟨su qs,st qs⟩) (abs_nonneg _)
    · rw [levi_off qs,abs_zero,mul_zero,mul_zero]
  let M:=fun z=>fullTestedMass (equation e z) G (fun p=>ENNReal.ofReal (χ p))
  have val(z):M z≠⊤:=(global_physical_pl op (fun p _=>analytic e z p) ag (fun p _ _=>aff_non e z p) (B z) sc nn hc su).2.2
  have pos:0≤2*Real.pi/D:=by positivity
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _≤∫⁻z,ENNReal.ofReal |error e B G χ H D z|+ENNReal.ofReal b*W z:=by
          apply lintegral_mono;intro z
          change ENNReal.ofReal _*M z≤_
          rw [←ENNReal.ofReal_toReal (val z),←ENNReal.ofReal_mul pos]
          have eq:(2*Real.pi/D)*(M z).toReal=error e B G χ H D z+P z:=by dsimp [M,error,P];ring
          rw [eq];exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ((ENNReal.ofReal_le_ofReal (abs_add_le ..)).trans
            ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).le.trans (add_le_add le_rfl (bound z))))
       _=_:=by
          rw [lintegral_add_right (f:=fun z=>ENNReal.ofReal |error e B G χ H D z|) (g:=fun z=>ENNReal.ofReal b*W z) (measurable_const.mul wm),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
