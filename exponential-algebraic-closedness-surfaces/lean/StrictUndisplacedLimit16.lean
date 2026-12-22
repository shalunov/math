module
public import StrictZeroOrdinaryMass16
public import StrictSmoothFormSplit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16 Ordinary16 Normal14 Density Weighted15
variable {d n e:ℕ} {W:Set (Point n)} {L:Layout W d} {X:Set (Vec n)} {π:Vec n→Vec 2}

theorem Catalogue.full_vanish (C:Catalogue L)(M:Model W e)(ih:Fin d)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    (A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)
    (K:Set (Vec n))(kc:IsCompact K)(B:TraceBank X π):
    Tendsto (fun ε=>C.positiveMeasure A B ε K) (𝓝[>]0) (𝓝 0):=by
  have cl:=prime_usual_closed hx
  have cv:=C.positiveMeasure_vanish M ih hx dim conic no A kf kp (K∩X) (kc.inter_right cl) inter_subset_right B
  apply cv.congr;intro ε;apply measure_inter_conull
  unfold positiveMeasure;rw [Measure.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i _=>B.graphMeasure_supported _ cl.measurableSet)

/-- The actual undisplaced positive smoothings tend vaguely to ZERO (not just
along a chosen subsequence) if the original ordinary contact sheet is absent. -/
theorem Catalogue.test_vanish (C:Catalogue L)(M:Model W e)(ih:Fin d)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    (A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)(B:TraceBank X π)
    {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:Vec n→E)(fc:Continuous f)(hs:HasCompactSupport f):
    Tendsto (fun ε=>∫x,f x ∂C.positiveMeasure A B ε) (𝓝[>]0) (𝓝 0):=by
  let K:=tsupport f
  obtain ⟨b,bh⟩:∃b:ℝ,∀u∈f '' K,‖u‖≤b:=(hs.image fc).isBounded.exists_norm_le
  let μ:=fun ε=>C.positiveMeasure A B ε
  have h0:Tendsto (fun ε=>ENNReal.ofReal b*μ ε K) (𝓝[>]0) (𝓝 0):=by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal b) (C.full_vanish M ih hx dim conic no A kf kp K hs B) (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_zero_iff_enorm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall (fun _=>by positivity)) (Eventually.of_forall _)
  intro ε
  calc _ ≤ ∫⁻x,‖f x‖ₑ ∂μ ε:=enorm_integral_le_lintegral_enorm f
       _ ≤ ∫⁻x,K.indicator (fun _=>ENNReal.ofReal b) x ∂μ ε:=by
             apply lintegral_mono;intro x;change ‖f x‖ₑ ≤ K.indicator (fun _=>ENNReal.ofReal b) x;by_cases hx:x∈K
             · rw [indicator_of_mem hx,←ofReal_norm];exact ENNReal.ofReal_le_ofReal (bh _ ⟨x,hx,rfl⟩)
             · rw [indicator_of_notMem hx,show f x=0 from notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds,enorm_zero]
       _ = _:=by rw [lintegral_indicator (isClosed_tsupport _).measurableSet,setLIntegral_const]
end EAC.ResultI.StrictCone.Newton16
end
