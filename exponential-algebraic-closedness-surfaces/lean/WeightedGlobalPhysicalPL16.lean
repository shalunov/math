module
public import WeightedPhysicalPL16
public import WeightedSignedPLGlue16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{U:Set PhysPlane}
def regularCurve (F:PhysPlane→ℂ)(U:Set PhysPlane):Set PhysPlane:={q|q∈U∧F q=0∧smoothGerm F q}
theorem regular_bank (op:IsOpen U)(an:AnalyticOnNhd ℂ F U):Nonempty (PatchBank F (regularCurve F U)):=by
  obtain ⟨V,vo,reg⟩:=regular_open (F:=F)
  have mf:Measurable (U.indicator F):=an.continuousOn.measurable_piecewise continuousOn_const op.measurableSet
  have eq:regularCurve F U=(U∩(U.indicator F) ⁻¹' {0})∩V:=by
    ext q;by_cases m:q∈U
    · by_cases z:F q=0
      · simp [regularCurve,m,z,reg q z]
      · simp [regularCurve,m,z]
    · simp [regularCurve,m]
  exact patch_bank (eq ▸ (op.measurableSet.inter (mf (measurableSet_singleton _))).inter vo.measurableSet) (fun _ h=>h.2.1) (fun _ h=>h.2.2)
theorem global_physical_pl (op:IsOpen U)(an:AnalyticOnNhd ℂ F U)(ag:AnalyticOnNhd ℂ G U)
    (active:∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)(B:PatchBank F (regularCurve F U)){χ:PhysPlane→ℝ}
    (sc:ContDiff ℝ 2 χ)(nn:∀p,0≤χ p)(hc:HasCompactSupport χ)(support:tsupport χ⊆U):SignedPL B G χ:=by
  apply signed_pl_locality B sc nn hc;intro p pm
  have pu:=support pm
  by_cases h:F p=0
  · obtain ⟨A⟩:=full_point_normalization (an p pu) h (active p pu h)
    have all:allRegular F (regularCurve F U) p:=by
      filter_upwards [op.mem_nhds pu] with q qm;exact fun z s=>⟨qm,z,s⟩
    obtain ⟨O,oo,om,pl⟩:=local_physical_pl A B all (ag p pu)
    exact ⟨O,oo.mem_nhds om,pl⟩
  · have m:{q|F q≠0}∈𝓝 p:=(an p pu).continuousAt.eventually_ne h
    exact ⟨_,m,fun _ _ _ ss=>B.off_zero_pl (fun _ v=>v) ss⟩
end EAC.ResultI.Weighted15.Divisor16
end
