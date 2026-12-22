module
public import WeightedAffineAbelian16
public import WeightedSubexponentialFlux16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem clipped_density {f:Plane→ℂ}{S E:Set Plane}(B:PatchBank f S)(em:MeasurableSet E)(L:SurfaceDensity):
    B.densityMeasure L E=(∫⁻x, ENNReal.ofReal (B.readL (fun q v=>E.indicator (fun p=>L p v) q) x) ∂B.paramVolume):=by
  rw [←B.region_action _ em];apply lintegral_congr;intro x
  by_cases sub:B.point x∈E <;>simp [sub,PatchBank.readL]
theorem integrated_darg (e:Frame){U E:Set Plane}(op:IsOpen U)(em:MeasurableSet E)
    (B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U)){χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)
    {G:Plane→ℂ}(ag:∀q∈tsupport χ,AnalyticAt ℂ G q):
    Measurable (fun z=>(B z).darg χ G E) ∧(∫⁻z,(B z).darg χ G E)=
      ENNReal.ofReal |LinearMap.det ((e.restrictScalars ℝ).symm:Plane→ₗ[ℝ]Plane)| *
        ∫⁻x in U∩E,ENNReal.ofReal |ambientFlux χ G x (e (0,1))|:=by
  let L:SurfaceDensity:=fun q v=>E.indicator (fun p=>|ambientFlux χ G p v|) q
  have wt:AreaWeight L:=by
    intro p v a;by_cases h:p∈E <;> simp [L,h,flux_weight χ G p v a,abs_mul,abs_of_nonneg (sq_nonneg ‖a‖)]
  have lm:Measurable (fun q=>L q (e (0,1))):=by
    have m:Measurable (fun q=>ambientFlux χ G q (e (0,1))):=(ambientFlux_measurable sc ag).comp (measurable_id.prodMk measurable_const)
    exact (continuous_abs.measurable.comp m).indicator em
  obtain ⟨m,eq⟩:=integrated_density e op B L wt lm
  have zEq:(fun z=>(B z).darg χ G E)=fun z=>∫⁻x,ENNReal.ofReal ((B z).readL L x) ∂(B z).paramVolume:=by
    funext z;exact clipped_density (B z) em _
  rw [zEq];refine ⟨m,eq.trans ?_⟩;congr 1
  rw [inter_comm U E,←Measure.restrict_restrict em,←lintegral_indicator em]
  apply lintegral_congr;intro x;by_cases s:x∈E <;>simp [L,s]
theorem total_fee {μ:Measure ℂ}{V flux old total:ℂ→ℝ≥0∞}
    (vm:Measurable V)(fm:Measurable flux)(om:Measurable old)(tm:Measurable total)
    {r a b c p:ℝ≥0∞}(rf:r≠⊤)(af:a≠⊤)(bf:b≠⊤)(cf:c≠⊤)(pf:p≠⊤)
    (bd:∀z,(V z+r*flux z)*p≤a*old z+b*total z+c*total z):
    ((∫⁻z,V z ∂μ)+r*∫⁻z,flux z ∂μ)*p ≤a*(∫⁻z,old z ∂μ)+b*(∫⁻z,total z ∂μ)+c*(∫⁻z,total z ∂μ):=by
  have ma : Measurable (fun z=>a*old z):=measurable_const.mul om
  have mb : Measurable (fun z=>a*old z+b*total z):=ma.add (measurable_const.mul tm)
  have paid:=lintegral_mono (μ:=μ) bd
  rw [lintegral_mul_const' p _ pf,lintegral_add_left vm,lintegral_const_mul' _ _ rf,
    lintegral_add_left mb,
    lintegral_add_left ma,lintegral_const_mul' _ _ af,lintegral_const_mul' _ _ bf,lintegral_const_mul' _ _ cf] at paid
  exact paid
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
