module
public import WeightedCurveMeasure16
public import WeightedPhysicalCollar16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:PhysPlane→ℂ}{p:PhysPlane}{S:Set PhysPlane}
theorem normalized_density (A:FullPointNormalization F p)(B:PatchBank F S)
    (all:∀ᶠq in 𝓝 p,F q=0→smoothGerm F q→q∈S):
    ∃O:Set PhysPlane,IsOpen O ∧p∈O ∧ ∀{W:Set PhysPlane},MeasurableSet W→W⊆O→
    ∀ (L:SurfaceDensity),AreaWeight L→
    B.densityMeasure L W=∑i,∫⁻z in A.D i ∩ A.branch i ⁻¹' W,surfaceIntegrand L (A.branch i) z:=by
  let E:=A.complete_germ (fun _=>univ) (fun _=>univ_mem)
  obtain ⟨O,sub,op,mem⟩:=_root_.mem_nhds_iff.mp ((E.and (punctured_regular A)).and all)
  refine ⟨O,op,mem,?_⟩;intro W wm wo L wl
  let T(i):=branchPts A i∩A.branch i ⁻¹' W
  let U(i:Fin A.atlas.size):=A.branch i '' T i
  have part(i):MeasurableSet (branchPts A i):=measurableSet_ball.diff (measurableSet_singleton _)
  have an(i):AnalyticOnNhd ℂ (A.branch i) (T i):=(A.analytic_br i).mono (fun _ m=>m.1.1)
  have tm(i):MeasurableSet (T i):=meas_part (part i) ((A.analytic_br i).continuousOn.mono sdiff_subset) wm
  have nj(i):InjOn (A.branch i) (T i):=fun _ x _ y eq=>(A.separated x.1 y.1 eq).2
  have hit(i):MapsTo (A.branch i) (T i) S:=by
    intro z m;have q:=sub (wo m.2);have rt:=A.branch_reads i m.1.1
    exact q.2 rt ((q.1.2 rt).resolve_left (A.br_ne i (show z≠0 from m.1.2)))
  have um(i):MeasurableSet (U i):=(tm i).image_of_continuousOn_injOn (an i).continuousOn (nj i)
  have dis:Pairwise (Disjoint on U):=by
    intro i j ne;apply disjoint_left.mpr
    rintro _ ⟨x,xm,rfl⟩ ⟨y,ym,eq⟩
    exact ne (A.separated xm.1 ym.1 eq.symm).1
  have same:(W \ {p})∩S=(⋃i,U i)∩S:=by
    ext q;constructor
    · rintro ⟨⟨qw,qn⟩,sm⟩
      obtain ⟨i,t,m,_,h⟩:=((sub (wo qw)).1.1 (B.zero q sm)).resolve_left qn
      exact ⟨mem_iUnion.mpr ⟨i,t,⟨m,(show A.branch i t∈W by rw [h];exact qw)⟩,h⟩,sm⟩
    · rintro ⟨qt,sm⟩;obtain ⟨i,t,tm,rfl⟩:=mem_iUnion.mp qt
      exact ⟨⟨tm.2,A.br_ne i (show t≠0 from tm.1.2)⟩,sm⟩
  rw [←measure_sdiff_null (s:=W) (B.density_atom L p),
    B.density_on L (wm.diff (measurableSet_singleton _)) (.iUnion um) same,measure_iUnion dis um,tsum_fintype]
  apply Finset.sum_congr rfl;intro i _
  have roots(z)(m:z∈T i):∀ᶠw in 𝓝 z,F (A.branch i w)=0:=by
    filter_upwards [(isOpen_ball.mem_nhds m.1.1 : A.D i∈𝓝 z)] with w hw;exact A.branch_reads i hw
  rw [show U i=A.branch i '' T i from rfl,B.density_chart L wl (tm i) (an i) (nj i) (hit i) roots]
  apply setLIntegral_congr
  have eq:T i=(A.D i∩A.branch i ⁻¹' W) \ {0}:=by ext t;change ((t∈A.D i∧t≠0)∧A.branch i t∈W)↔((t∈A.D i∧A.branch i t∈W)∧t≠0);tauto
  rw [eq];exact sdiff_null_ae_eq_self (measure_singleton _)
end EAC.ResultI.Weighted15.Divisor16
end
