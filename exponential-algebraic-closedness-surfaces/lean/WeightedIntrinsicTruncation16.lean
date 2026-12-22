module
public import WeightedGlobalTruncation16
public import WeightedMeasuredDarg16
public import WeightedDepthAreaLower16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem PatchBank.region_action {F:PhysPlane→ℂ}{S E:Set PhysPlane}(B:PatchBank F S)(L:SurfaceDensity)(em:MeasurableSet E):
    (∫⁻x,E.indicator (fun _=>ENNReal.ofReal (B.readL L x)) (B.point x) ∂B.paramVolume)=B.densityMeasure L E:=by
  rw [B.volume_lintegral,B.density_apply _ em,PatchBank.action]
  apply tsum_congr;intro i
  let J:=B.piece i∩(B.C i).φ ⁻¹' E
  have jm:MeasurableSet J:=meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) em
  calc _=∫⁻z in B.piece i,J.indicator (surfaceIntegrand L (B.C i).φ) z:=by
          apply setLIntegral_congr_fun (B.pm i);intro z zm
          change E.indicator (fun _=>ENNReal.ofReal (B.readL L (i,z))) (B.point (i,z))=J.indicator (surfaceIntegrand L (B.C i).φ) z
          by_cases q:(B.C i).φ z∈E
          · rw [indicator_of_mem (show B.point (i,z)∈E from q),indicator_of_mem (show z∈J from ⟨zm,q⟩)];rfl
          · rw [indicator_of_notMem (show B.point (i,z)∉E from q),indicator_of_notMem (show z∉J from fun u=>q u.2)]
       _=_:=by rw [lintegral_indicator jm,Measure.restrict_restrict jm,inter_eq_left.mpr (show J⊆B.piece i from inter_subset_left)]
theorem deep_measurable {G:PhysPlane→ℂ}{χ:PhysPlane→ℝ}{U:Set PhysPlane}(o:IsOpen U)(cg:ContinuousOn G U)(su:tsupport χ⊆U)(a:ℝ):
    MeasurableSet (deep a G χ):=by
  have e:deep a G χ=tsupport χ∩depthRegion U G (Real.exp (a+1)):=by
    ext q;constructor
    · rintro ⟨m,n⟩;exact ⟨m,su m,n⟩
    · rintro ⟨m,_,n⟩;exact ⟨m,n⟩
  rw [e];exact (isClosed_tsupport _).measurableSet.inter (depthRegion_meas o cg _)
theorem intrinsic_truncation:
    ∃K:ℝ,1≤K ∧∀{F G:PhysPlane→ℂ}{U:Set PhysPlane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ G U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→∀B:PatchBank F (regularCurve F U),∀{χ:PhysPlane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→
    tsupport χ⊆U→(∀p,0≤χ p)→∀a:ℝ,
    ENNReal.ofReal |(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal-
      ∫x,B.readL (capLevi a G χ) x ∂B.paramVolume|≤ENNReal.ofReal K*B.darg χ G (deep a G χ):=by
  obtain ⟨K,kp,h⟩:=global_truncation
  refine ⟨K,kp,?_⟩;intro F G U op af ag active B χ sc hc sub nn a
  have e:=B.region_action (fun q v=>|ambientFlux χ G q v|) (deep_measurable op ag.continuousOn sub a)
  exact (h op af ag active B sc hc sub nn a).trans_eq (congrArg (fun z=>ENNReal.ofReal K*z) e)
end EAC.ResultI.Weighted15.Divisor16
end
