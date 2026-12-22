module
public import WeightedSliceTransverse16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
def cutOrder (F:Plane→ℂ)(e:Plane≃L[ℂ]Plane)(p:Plane):ℕ:=
    (analyticOrderAt (fun s=>F (e ((e.symm p).1,s))) (e.symm p).2).toNat
def projectedTotal (F:Plane→ℂ)(e:Plane≃L[ℂ]Plane)(U:Set Plane)(χ:Plane→ℝ≥0∞):ℝ≥0∞:=
    ∫⁻z,sliceAction (readProjection e) {p∈U|F p=0} (fun p=>χ p*(cutOrder F e p:ℝ≥0∞)) z
theorem reduced_order_comparison {F:Plane→ℂ}{U:Set Plane}(op:IsOpen U)(af:AnalyticOnNhd ℂ F U)
    (act:∀p∈U,F p=0→¬F=ᶠ[𝓝 p]0)(B:PatchBank F (regularCurve F U))(e:Plane≃L[ℂ]Plane){χ:Plane→ℝ≥0∞}(cm:Measurable χ)
    (bad:Set Plane)(rank:∀p∈U,F p=0→p∉bad→fderiv ℂ F p≠0):
    let orig:=∫⁻x,χ x ∂B.densityMeasure (fun _ v=>‖readProjection e v‖^2)
    orig≤projectedTotal F e U χ ∧ projectedTotal F e U χ≤orig+projectedTotal F e U (bad.indicator χ):=by
  let Z:={p∈U|F p=0};let L:=readProjection e
  obtain ⟨mZ,eqZ⟩:=full_reduced_coarea af act B L cm
  change _≤_ ∧ _≤_+_;rw [eqZ];unfold projectedTotal
  have zm:MeasurableSet Z:=by
    let f:=U.indicator F
    have h:Measurable f:=af.continuousOn.measurable_piecewise continuousOn_const op.measurableSet
    have eq:Z=U∩f ⁻¹' {0}:=by ext p;apply and_congr_right;intro m;simp [f,m]
    rw [eq];exact op.measurableSet.inter (h (measurableSet_singleton _))
  have each:∀ᵐz:ℂ,∀p∈Z∩L ⁻¹' {z}, 0<cutOrder F e p ∧(p∉bad→cutOrder F e p=1):=by
    filter_upwards [transverse_slices op af act e,fibre_order_one op af act e] with z live one
    intro p hp
    let u:ℂ:=(e.symm p).2
    have z0:(e.symm p).1=z:=hp.2
    have pp:e (z,u)=p:=by unfold u;rw [←z0,Prod.mk.eta,e.apply_symm_apply]
    have af':AnalyticAt ℂ (fun y=>F (e (z,y))) u:=(af _ hp.1.1).comp_of_eq ((e.analyticAt _).comp (analyticAt_const.prod analyticAt_id)) pp
    have fac:cutOrder F e p=(analyticOrderAt (fun s=>F (e (z,s))) u).toNat:=by simp only [cutOrder,z0,u]
    rw [fac];have fr:F (e (z,u))=0:=pp ▸ hp.1.2
    have un:e (z,u)∈U:=pp ▸ hp.1.1
    have nt:=mt analyticOrderAt_eq_top.mp (live u un fr)
    obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp nt
    constructor
    · rw [←hk,ENat.toNat_coe];by_contra! h
      have zc:k=0:=by omega
      exact (af'.analyticOrderAt_eq_zero.mp (by simpa [zc] using hk.symm)) fr
    · intro good;rw [one u un fr (pp ▸ rank p hp.1.1 hp.1.2 good)];rfl
  constructor
  · apply lintegral_mono_ae;filter_upwards [each] with z hz
    apply setLIntegral_mono' (μ:=Measure.count) (zm.inter (L.continuous.measurable (measurableSet_singleton _)))
    intro p pm;exact le_mul_of_one_le_right (bot_le : 0≤χ p) (by exact_mod_cast (hz p pm).1)
  · rw [←lintegral_add_left' mZ]
    apply lintegral_mono_ae;filter_upwards [each] with z hz
    unfold sliceAction
    rw [←lintegral_add_left cm]
    apply setLIntegral_mono' (μ:=Measure.count) (zm.inter (L.continuous.measurable (measurableSet_singleton _)))
    intro p pm;by_cases b:p∈bad
    · rw [indicator_of_mem b];exact le_add_left le_rfl
    · rw [indicator_of_notMem b,(hz p pm).2 b];simp
end EAC.ResultI.Weighted15.Divisor16
end
