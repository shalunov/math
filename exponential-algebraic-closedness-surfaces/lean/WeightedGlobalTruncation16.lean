module
public import WeightedGlobalPhysicalCut16
public import WeightedPhysicalAreaLower16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{U:Set PhysPlane}
def deep (a:ℝ)(G:PhysPlane→ℂ)(χ:PhysPlane→ℝ):Set PhysPlane:={q|q∈tsupport χ ∧ ‖G q‖≤Real.exp (a+1)}
theorem global_truncation:
    ∃K:ℝ,1≤K ∧ ∀{F G:PhysPlane→ℂ}{U:Set PhysPlane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ G U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→∀B:PatchBank F (regularCurve F U),∀{χ:PhysPlane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→
    tsupport χ⊆U→(∀p,0≤χ p)→∀a:ℝ,
    ENNReal.ofReal |(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal-
        ∫x,B.readL (capLevi a G χ) x ∂B.paramVolume|≤
    ENNReal.ofReal K*∫⁻x,(deep a G χ).indicator (fun _=>ENNReal.ofReal |B.readL (ambientFlux χ G) x|) (B.point x) ∂B.paramVolume:=by
  obtain ⟨K,kp,bound⟩:=cutFactor_bounded
  refine ⟨K,kp,?_⟩;intro F G U op an ag active B χ sc hc sup nn a
  have pl:=global_physical_pl op an ag active B sc nn hc sup
  have ct:=global_physical_cut op an ag active B sc hc sup a
  let T:=B.readL (ambientFlux χ G);let H:=B.readL (slopeFlux a G χ)
  have eq:(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal-
      (∫x,B.readL (capLevi a G χ) x ∂B.paramVolume)=(∫x,H x-T x ∂B.paramVolume):=by
    rw [integral_sub ct.2.1 pl.1,ct.2.2];rw [pl.2.1];ring
  rw [eq];have ir:Integrable (fun x=>H x-T x) B.paramVolume:=ct.2.1.sub pl.1
  have b:=norm_integral_le_integral_norm (μ:=B.paramVolume) (fun x=>H x-T x)
  simp only [Real.norm_eq_abs] at b
  apply (ENNReal.ofReal_le_ofReal b).trans
  rw [ofReal_integral_eq_lintegral_ofReal ir.abs (ae_of_all _ (fun _=>abs_nonneg _)),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono;intro x
  have fac:H x-T x=(slope a (G (B.point x))-1)*T x:=by unfold H T PatchBank.readL slopeFlux;ring
  change ENNReal.ofReal |H x-T x|≤ENNReal.ofReal K*(deep a G χ).indicator (fun _=>ENNReal.ofReal |T x|) (B.point x)
  rw [fac,abs_mul]
  by_cases d:B.point x∈deep a G χ
  · rw [indicator_of_mem d,←ENNReal.ofReal_mul (zero_le_one.trans kp)]
    have le:|slope a (G (B.point x))-1|≤K:=by simpa [slope,abs_sub_comm] using bound a id (G (B.point x))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right le (abs_nonneg _))
  · rw [indicator_of_notMem d,mul_zero]
    by_cases n:B.point x∈tsupport χ
    · have hi:Real.exp (a+1)<‖G (B.point x)‖:=lt_of_not_ge (fun le=>d ⟨n,le⟩)
      have sl:slope a (G (B.point x))=1:=cutFactor_high (f:=id) hi
      simp [sl]
    · have tz:T x=0:=flux_off n _;simp [tz]
end EAC.ResultI.Weighted15.Divisor16
end
