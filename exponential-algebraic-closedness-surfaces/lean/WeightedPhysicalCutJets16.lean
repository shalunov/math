module
public import WeightedPhysicalPL16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}{S:Set PhysPlane}
def cap (a:ℝ)(y:ℂ):ℝ:=cutPotential a id y
def slope (a:ℝ)(y:ℂ):ℝ:=cutFactor a id y
theorem cap_meas (a:ℝ):Measurable (cap a):=by
  unfold cap cutPotential
  exact measurable_const.add ((hinge_sm (k:=1)).continuous.measurable.comp ((Real.measurable_log.comp (measurable_const.max continuous_norm.measurable)).sub measurable_const))
theorem slope_meas (a:ℝ):Measurable (slope a):=by
  unfold slope cutFactor
  exact ((hinge_sm (k:=1)).continuous_deriv_one.measurable.comp ((Real.measurable_log.comp continuous_norm.measurable).sub measurable_const)).ite (measurableSet_lt measurable_const continuous_norm.measurable) measurable_const
theorem levi_off {χ:PhysPlane→ℝ}{q:PhysPlane}(n:q∉tsupport χ)(v:PhysPlane):curveLevi χ q v=0:=by
  have no:q∉tsupport (fderiv ℝ χ):=fun h=>n (tsupport_fderiv_subset ℝ h)
  simp [curveLevi,fderiv_of_notMem_tsupport ℝ no]
theorem lap_off {h:ℂ→ℝ}{z:ℂ}(n:z∉tsupport h):testLap h z=0:=by
  have no(v:ℂ):z∉tsupport (dir h v):=fun ht=>n (tsupport_fderiv_apply_subset ℝ v ht)
  simp only [testLap,dir,fderiv_of_notMem_tsupport ℝ (no 1),fderiv_of_notMem_tsupport ℝ (no I),ContinuousLinearMap.zero_apply,add_zero]
theorem levi_meas {χ:PhysPlane→ℝ}(sc:ContDiff ℝ 2 χ):Measurable (uncurry (curveLevi χ)):=by
  have d:Continuous (fderiv ℝ (fderiv ℝ χ)):=(sc.fderiv_right (m:=1) (by decide)).continuous_fderiv one_ne_zero
  have t:Continuous (fun x:Plane×Plane=>I • x.2):=continuous_snd.const_smul I
  exact (((d.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd).measurable.add ((((d.comp continuous_fst).clm_apply t).clm_apply t).measurable)
theorem weight_local_meas {χ:PhysPlane→ℝ}(good:∀q∈tsupport χ,AnalyticAt ℂ G q)
    {L:SurfaceDensity}(bl:Measurable (uncurry L))(off:∀q∉tsupport χ,∀v,L q v=0){k:ℂ→ℝ}(mk:Measurable k):
    Measurable (uncurry (fun q v=>k (G q)*L q v)):=by
  let O: Set PhysPlane:={q|AnalyticAt ℂ G q}
  have op:IsOpen O:=isOpen_iff_mem_nhds.mpr fun _ h=>AnalyticAt.eventually_analyticAt h
  have ag:AnalyticOnNhd ℂ G O:=fun _ h=>h
  have mg:Measurable (O.indicator G):=ag.continuousOn.measurable_piecewise continuousOn_const op.measurableSet
  have m:Measurable (fun t:PhysPlane×PhysPlane=>k ((O.indicator G) t.1)*L t.1 t.2):=(mk.comp (mg.comp measurable_fst)).mul bl
  convert m using 1;ext t;by_cases inside:t.1∈O
  · simp [uncurry,inside]
  · simp only [uncurry,off t.1 (fun ok=>inside (good _ ok)),mul_zero]
theorem cut_read_br {A:FullPointNormalization F p}(C:TestCollar A G){χ:PhysPlane→ℝ}(sc:ContDiff ℝ 2 χ)(s:support χ⊆C.O)
    (s':tsupport χ⊆C.O)(good:∀q∈tsupport χ,AnalyticAt ℂ G q)(i:Fin A.atlas.size)(z:ℂ):
    testLap (χ∘A.branch i) z=curveLevi χ (A.branch i z) (deriv (A.branch i) z) ∧
    testFlux (χ∘A.branch i) (G∘A.branch i) z=ambientFlux χ G (A.branch i z) (deriv (A.branch i) z):=by
    by_cases m:z∈A.D i
    · have an:=A.analytic_br i z m;refine ⟨testLap_curve an sc,?_⟩
      by_cases n:A.branch i z∈tsupport χ
      · exact true_flux an (sc.differentiable (by decide) _) (good _ n).differentiableAt
      · simp [testFlux,ambientFlux,fderiv_comp z (sc.differentiable (by decide) _) (an.differentiableAt.restrictScalars ℝ),fderiv_of_notMem_tsupport ℝ n]
    · have sp:z∉tsupport (χ∘A.branch i):=fun v=>m (C.sub i (ball_subset_closedBall ((C.pull sc s i).2.2 v)))
      have ns:A.branch i z∉tsupport χ:=fun v=>m (C.sub i (by rw [mem_closedBall,dist_zero_right];exact ((C.lift i z (s' v)).trans (half_lt_self (C.pos i))).le))
      simp [lap_off sp,levi_off ns,testFlux,ambientFlux,fderiv_of_notMem_tsupport ℝ sp,fderiv_of_notMem_tsupport ℝ ns]
end EAC.ResultI.Weighted15.Divisor16
end
