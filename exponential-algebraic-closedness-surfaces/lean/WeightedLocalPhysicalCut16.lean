module
public import WeightedPhysicalCutJets16
public import WeightedGlobalPhysicalPL16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}{S:Set PhysPlane}
def capLevi (a:ℝ)(G:PhysPlane→ℂ)(χ:PhysPlane→ℝ)(q v:PhysPlane):ℝ:=cap a (G q)*curveLevi χ q v
def slopeFlux (a:ℝ)(G:PhysPlane→ℂ)(χ:PhysPlane→ℝ)(q v:PhysPlane):ℝ:=slope a (G q)*ambientFlux χ G q v
def CutPL (B:PatchBank F S)(G:PhysPlane→ℂ)(a:ℝ)(χ:PhysPlane→ℝ):Prop:=
    Integrable (B.readL (capLevi a G χ)) B.paramVolume ∧ Integrable (B.readL (slopeFlux a G χ)) B.paramVolume ∧
    (∫x,B.readL (capLevi a G χ) x ∂B.paramVolume)= -(∫x,B.readL (slopeFlux a G χ) x ∂B.paramVolume)
theorem flux_off {χ:PhysPlane→ℝ}{q:PhysPlane}(n:q∉tsupport χ)(v:PhysPlane):ambientFlux χ G q v=0:=by simp [ambientFlux,fderiv_of_notMem_tsupport ℝ n]
theorem local_physical_cut (A:FullPointNormalization F p)(B:PatchBank F S)(all:allRegular F S p)(ag:AnalyticAt ℂ G p):
    ∃O:Set PhysPlane,IsOpen O∧p∈O ∧∀χ:PhysPlane→ℝ,ContDiff ℝ 2 χ→tsupport χ⊆O→∀a:ℝ,CutPL B G a χ:=by
  obtain ⟨C⟩:=test_collar A ag
  obtain ⟨W,ow,wp,inc,j⟩:=local_signed_join A B all C
  let O:=W∩{q|AnalyticAt ℂ G q}
  have geo:IsOpen {q|AnalyticAt ℂ G q}:=isOpen_iff_mem_nhds.mpr fun _ h=>AnalyticAt.eventually_analyticAt h
  refine ⟨O,ow.inter geo,⟨wp,ag⟩,?_⟩
  intro χ sc ss a
  have good:∀q∈tsupport χ,AnalyticAt ℂ G q:=fun q h=>(ss h).2
  have s':tsupport χ⊆C.O:=ss.trans (inter_subset_left.trans inc)
  have s:support χ⊆C.O:=(subset_tsupport χ).trans s'
  have pl(i:Fin A.atlas.size):=tested_cut (f:=G∘A.branch i) a (C.pull sc s i).1 (C.pull sc s i).2.1 ((C.an i).mono ((C.pull sc s i).2.2.trans ball_subset_closedBall))
  have el(i:Fin A.atlas.size):(fun z=>testLap (χ∘A.branch i) z*cutPotential a (G∘A.branch i) z)=
      fun z=>capLevi a G χ (A.branch i z) (deriv (A.branch i) z):=by
    ext z;rw [(cut_read_br C sc s s' good i z).1,mul_comm];rfl
  have ef(i:Fin A.atlas.size):(fun z=>cutFactor a (G∘A.branch i) z*testFlux (χ∘A.branch i) (G∘A.branch i) z)=
      fun z=>slopeFlux a G χ (A.branch i z) (deriv (A.branch i) z):=by
    ext z;rw [(cut_read_br C sc s s' good i z).2];rfl
  have lm:=weight_local_meas good (levi_meas sc) (fun _ n=>levi_off n) (cap_meas a)
  have fm:=weight_local_meas good (ambientFlux_measurable sc good) (fun _ n=>flux_off n) (slope_meas a)
  have L:=j (capLevi a G χ) (mul_weight (levi_weight χ) _) (fun q no v=>by
    have ns:q∉tsupport χ:=fun m=>no (ss m).1
    simp [capLevi,levi_off ns]) (B.meas_physical lm) (fun i=>el i ▸ (pl i).1)
  have H:=j (slopeFlux a G χ) (mul_weight (flux_weight χ G) _) (fun q no v=>by
    have ns:q∉tsupport χ:=fun m=>no (ss m).1
    simp [slopeFlux,flux_off ns]) (B.meas_physical fm) (fun i=>ef i ▸ (pl i).2.1)
  refine ⟨L.1,H.1,?_⟩
  rw [L.2,H.2,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _=>by simpa only [el,ef] using (pl i).2.2)
end EAC.ResultI.Weighted15.Divisor16
end
