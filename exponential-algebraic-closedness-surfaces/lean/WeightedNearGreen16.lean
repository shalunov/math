module
public import WeightedLogRampLevi16
public import WeightedTruncatedL1Cost16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem smooth_extension {u:Plane→ℝ}{K U:Set Plane}(kc:IsCompact K)(inc:K⊆U)(op:IsOpen U)
    (uc:∀p∈U,ContDiffAt ℝ 2 u p):∃v:Plane→ℝ,ContDiff ℝ 2 v∧∀p∈K,v=ᶠ[𝓝 p]u:=by
  obtain ⟨J,ρ,ok,one⟩:=physical_partition kc (fun _=>U) (fun x=>op.mem_nhds (inc x.property))
  let f(j:J)(q:Plane):=u q*ρ j q
  have fc(j:J):ContDiff ℝ 2 (f j):=by
    apply contDiff_iff_contDiffAt.mpr;intro p;by_cases m:p∈tsupport (ρ j)
    · exact (uc p ((ok j).2.2.1 m)).mul (ok j).1.contDiffAt
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with q h
      simp [f,h]
  refine ⟨(fun q=>∑j,f j q),ContDiff.sum fun j _=>fc j,?_⟩;intro q m
  filter_upwards [one q m] with y hy;change ∑j:J,u y*ρ j y=u y;rw [←Finset.mul_sum,hy,mul_one]
theorem levi_congr {f g:Plane→ℝ}{q:Plane}(e:f=ᶠ[𝓝 q]g)(v:Plane):curveLevi f q v=curveLevi g q v:=by
  have d:(fderiv ℝ f)=ᶠ[𝓝 q] fderiv ℝ g:=e.eventuallyEq_nhds.mono fun _ h=>h.fderiv_eq
  simp [curveLevi,d.fderiv_eq]
theorem green_near (op:IsOpen U)(an:AnalyticOnNhd ℂ F U)(active:∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)
    (B:PatchBank F (regularCurve F U)){χ u:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(ss:tsupport χ⊆U)
    (uc:∀p∈U,ContDiffAt ℝ 2 u p):Green B u χ:=by
  obtain ⟨v,vc,eq⟩:=smooth_extension hc ss op uc
  have ee:pairLevi u χ=pairLevi v χ:=by
    funext q t;by_cases m:q∈tsupport χ
    · simp [pairLevi,(eq q m).eq_of_nhds]
    · simp [pairLevi,levi_off m]
  have ff:pairLevi χ u=pairLevi χ v:=by
    funext q t;by_cases m:q∈tsupport χ
    · simp [pairLevi,levi_congr (eq q m)]
    · simp [pairLevi,image_eq_zero_of_notMem_tsupport m]
  have orig:=global_green op an active B sc hc ss vc
  unfold Green at *;rw [ee,ff];exact orig
namespace DepthCut
theorem positive_spatial_ramp {g:Plane→ℂ}{q:Plane}(ag:AnalyticAt ℂ g q){c:ℝ}(hc:0<c)(d:ℝ)(v:Plane):
    0≤curveLevi (logRamp c d∘g) q v:=by
  let l:ℂ→Plane:=fun z=>q+z • v
  have la:AnalyticAt ℂ l 0:=analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have l0:l 0=q:=by simp [l]
  have dv:deriv l 0=v:=by simpa [l] using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add q |>.deriv
  let O:= {x|AnalyticAt ℂ g x}
  have op:IsOpen O:=isOpen_iff_mem_nhds.mpr (fun x a=>AnalyticAt.eventually_analyticAt a)
  have sm(x)(xm:x∈O):ContDiffAt ℝ 2 (logRamp c d ∘g) x:=((smooth_logRamp hc d).of_le (by decide)).contDiffAt.comp x (((show AnalyticAt ℂ g x from xm).contDiffAt (n:=2)).restrict_scalars ℝ)
  obtain ⟨u,uc,eq⟩:=smooth_extension (isCompact_singleton (x:=q)) (singleton_subset_iff.mpr ag) op sm
  have close:=eq q (mem_singleton _)
  have same:u∘l =ᶠ[𝓝 0] (logRamp c d∘g)∘l:=close.comp_tendsto (l0 ▸ la.continuousAt)
  have lap:testLap (u∘l) 0=testLap ((logRamp c d∘g)∘l) 0:=by
    have hd(v):dir (u∘l) v =ᶠ[𝓝 0] dir ((logRamp c d∘g)∘l) v:=same.eventuallyEq_nhds.mono fun _ h=>congrArg (fun L:ℂ→L[ℝ]ℝ=>L v) h.fderiv_eq
    simp only [testLap,dir,(hd 1).fderiv_eq,(hd I).fderiv_eq]
  have non:=lap_logRamp (ag.comp_of_eq la l0) hc d
  rw [←levi_congr close,←dv,←l0,←testLap_curve la uc,lap];exact non
end DepthCut
end EAC.ResultI.Weighted15.Divisor16
end
