module
public import WeightedSmallBadCut16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem darg_agrees {f G:Plane→ℂ}{S E:Set Plane}(B:PatchBank f S){a b:Plane→ℝ}(em:MeasurableSet E)
    (agree:∀p∈E∩S,fderiv ℝ a p=fderiv ℝ b p):
    B.darg a G E=B.darg b G E:=by
  rw [PatchBank.darg,PatchBank.darg,←B.region_action _ em,←B.region_action _ em]
  apply lintegral_congr_ae
  filter_upwards [B.volume_mem] with x xm
  by_cases m:B.point x∈E
  · have sm:B.point x∈S:=B.total.subset (mem_iUnion.mpr ⟨x.1,xm.2⟩)
    simp only [indicator_of_mem m,PatchBank.readL,ambientFlux,agree _ ⟨m,sm⟩]
  · simp only [indicator_of_notMem m]
theorem deep_split {f g G:Plane→ℂ}{U:Set Plane}(op:IsOpen U)(ag:AnalyticOnNhd ℂ g U)(aG:AnalyticOnNhd ℂ G U)
    (B:PatchBank f (regularCurve f U)){χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(su:tsupport χ⊆U)
    (nn:∀q,0≤χ q){c:ℝ}(cp:0<c)(a:ℝ):
    let cut:=badCut χ c g;let E:=deep a G χ;let side:=depthRegion U g (Real.exp (-5/c))
    B.darg cut G (deep a G cut) ≤ B.darg χ G E+B.darg cut G (E\side):=by
  intro cut E side
  have data:=bad_cutoff sc hc nn su ag cp
  have e0:MeasurableSet E:=deep_measurable op aG.continuousOn su a
  have sm:MeasurableSet side:=depthRegion_meas op ag.continuousOn _
  have incl:deep a G cut ⊆ E:=fun _ q=>⟨data.2.2.1 q.1,q.2⟩
  have agree:B.darg cut G (E∩side)=B.darg χ G (E∩side):=by
    apply darg_agrees B (e0.inter sm);intro p p0
    have pu:p∈U:=p0.1.2.1
    have lt:‖g p‖<Real.exp (-4/c):=p0.1.2.2.trans_lt (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) cp))
    have small:∀ᶠq in 𝓝 p,‖g q‖<Real.exp (-4/c):=(ag p pu).continuousAt.norm.eventually_lt continuousAt_const lt
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [small] with q h;exact data.2.2.2.2 q h.le
  refine (measure_mono (μ:=B.darg cut G) incl).trans ?_
  rw [show E=(E∩side)∪(E\side) by ext;simp] at ⊢
  -- Split only the left-hand mass.
  calc _≤B.darg cut G (E∩side)+B.darg cut G (E\side):=measure_union_le .. 
       _≤_:=by rw [agree];gcongr <;> intro x hx <;> simp_all
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
