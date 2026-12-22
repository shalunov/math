module
public import WeightedSignedJoin16
public import WeightedCanonicalFlux16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}{S:Set PhysPlane}
theorem PatchBank.meas_physical (B:PatchBank F S){L:SurfaceDensity}(lm:Measurable (uncurry L)):
    AEStronglyMeasurable (B.readL L) B.paramVolume:=by
  apply B.read_measurable;intro i
  have an:(AnalyticOnNhd ℂ (B.C i).φ (B.piece i)):=(B.C i).φa.mono inter_subset_left
  exact lm.comp_aemeasurable ((an.continuousOn.aemeasurable (B.pm i)).prodMk (an.deriv.continuousOn.aemeasurable (B.pm i)))
theorem ambientFlux_measurable {χ:PhysPlane→ℝ}(sc:ContDiff ℝ 2 χ)(good:∀q∈tsupport χ,AnalyticAt ℂ G q):
    Measurable (uncurry (ambientFlux χ G)):=by
  let O: Set PhysPlane:={q|AnalyticAt ℂ G q}
  have op:IsOpen O:=isOpen_iff_mem_nhds.mpr fun _ h=>AnalyticAt.eventually_analyticAt h
  have ag:AnalyticOnNhd ℂ G O:=fun _ h=>h
  let g:=O.indicator G;let h:=O.indicator (fderiv ℂ G)
  have mg:Measurable g:=ag.continuousOn.measurable_piecewise continuousOn_const op.measurableSet
  have mh:Measurable h:=ag.fderiv.continuousOn.measurable_piecewise continuousOn_const op.measurableSet
  let L(q v:PhysPlane):ℝ:=fderiv ℝ χ q (conj ((h q v)/g q) • v)
  have ev:Continuous (fun t:(PhysPlane→L[ℂ]ℂ)×PhysPlane=>t.1 t.2):=continuous_fst.clm_apply continuous_snd
  have ev':Continuous (fun t:(PhysPlane→L[ℝ]ℝ)×PhysPlane=>t.1 t.2):=continuous_fst.clm_apply continuous_snd
  have v:Measurable (fun t:PhysPlane×PhysPlane=>h t.1 t.2):=ev.measurable.comp ((mh.comp measurable_fst).prodMk measurable_snd)
  have m:Measurable (uncurry L):=by
    have d:Measurable (fun t:PhysPlane×PhysPlane=>fderiv ℝ χ t.1):=(sc.continuous_fderiv (by decide)).measurable.comp measurable_fst
    exact ev'.measurable.comp (d.prodMk ((Complex.continuous_conj.measurable.comp (v.div (mg.comp measurable_fst))).smul measurable_snd))
  convert m using 1;ext t;by_cases inside:t.1∈O
  · simp [uncurry,L,ambientFlux,h,g,inside]
  · have out:t.1∉tsupport χ:=fun z=>inside (good _ z)
    simp [uncurry,L,ambientFlux,fderiv_of_notMem_tsupport ℝ out]
theorem local_physical_pl (A:FullPointNormalization F p)(B:PatchBank F S)(all:allRegular F S p)(ag:AnalyticAt ℂ G p):
    ∃O:Set PhysPlane,IsOpen O∧p∈O ∧∀χ:PhysPlane→ℝ,ContDiff ℝ 2 χ→(∀q,0≤χ q)→tsupport χ⊆O→
      Integrable (B.readL (ambientFlux χ G)) B.paramVolume ∧
      (∫x,B.readL (ambientFlux χ G) x ∂B.paramVolume)= -(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal ∧
      fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))≠⊤:=by
  obtain ⟨C⟩:=test_collar A ag
  obtain ⟨W,ow,wp,inc,j⟩:=local_signed_join A B all C
  let O:=W∩{q|AnalyticAt ℂ G q}
  have geo:IsOpen {q|AnalyticAt ℂ G q}:=isOpen_iff_mem_nhds.mpr fun _ h=>AnalyticAt.eventually_analyticAt h
  refine ⟨O,ow.inter geo,⟨wp,ag⟩,?_⟩
  intro χ sc nn ss
  have good:∀q∈tsupport χ,AnalyticAt ℂ G q:=fun q h=>(ss h).2
  have s:support χ⊆C.O:=(subset_tsupport χ).trans (ss.trans (inter_subset_left.trans inc))
  have pl:=C.pl s sc nn
  have out(q)(nq:q∉W)(v):ambientFlux χ G q v=0:=by
    have ns:q∉tsupport χ:=fun z=>nq (ss z).1
    simp [ambientFlux,fderiv_of_notMem_tsupport ℝ ns]
  have eq(i:Fin A.atlas.size):testFlux (χ∘A.branch i) (G∘A.branch i)=fun z=>ambientFlux χ G (A.branch i z) (deriv (A.branch i) z):=by
    ext z;by_cases m:z∈A.D i
    · have an:=A.analytic_br i z m
      by_cases n:A.branch i z∈tsupport χ
      · exact true_flux an (sc.differentiable (by decide) _) (good _ n).differentiableAt
      · simp [testFlux,ambientFlux,fderiv_comp z (sc.differentiable (by decide) _) (an.differentiableAt.restrictScalars ℝ),fderiv_of_notMem_tsupport ℝ n]
    · have sp:z∉tsupport (χ∘A.branch i):=fun v=>m (C.sub i (ball_subset_closedBall ((C.pull sc s i).2.2 v)))
      have ns:A.branch i z∉tsupport χ:=fun v=>m (C.sub i (by rw [mem_closedBall,dist_zero_right];exact ((C.lift i z (inc (ss v).1)).trans (half_lt_self (C.pos i))).le))
      simp [testFlux,ambientFlux,fderiv_of_notMem_tsupport ℝ sp,fderiv_of_notMem_tsupport ℝ ns]
  have applyj:=j _ (flux_weight χ G) out (B.meas_physical (ambientFlux_measurable sc good)) (fun i=>eq i ▸ pl.1 i)
  refine ⟨applyj.1,applyj.2.trans ?_,?_⟩
  · simpa only [eq] using pl.2
  · rw [C.counts s nn];exact ENNReal.ofReal_ne_top
end EAC.ResultI.Weighted15.Divisor16
end
