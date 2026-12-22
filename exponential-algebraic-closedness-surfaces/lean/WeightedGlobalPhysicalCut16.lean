module
public import WeightedLocalPhysicalCut16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{U S:Set PhysPlane}
theorem curveLevi_sum {I:Type*}[Fintype I](f:I→PhysPlane→ℝ)(fc:∀i,ContDiff ℝ 2 (f i))(q v:PhysPlane):
    curveLevi (fun y=>∑i,f i y) q v=∑i,curveLevi (f i) q v:=by
  have df:(fderiv ℝ fun y=>∑i,f i y)=fun y=>∑i,fderiv ℝ (f i) y:=funext fun y=>fderiv_fun_sum (fun i _=>(fc i).differentiable (by decide) y)
  simp only [curveLevi,df,fderiv_fun_sum (fun i _=>((fc i).fderiv_right (m:=1) (by decide)).differentiable one_ne_zero q),ContinuousLinearMap.sum_apply,Finset.sum_add_distrib]
theorem PatchBank.off_zero_cut (B:PatchBank F S){O:Set PhysPlane}(off:∀q∈O,F q≠0){χ:PhysPlane→ℝ}(s:tsupport χ⊆O)(a:ℝ):CutPL B G a χ:=by
  have ns:∀ᵐx ∂B.paramVolume,B.point x∉tsupport χ:=by
    filter_upwards [B.volume_mem] with x xm;exact fun h=>off _ (s h) (((B.C x.1).reads x.2 xm.1).1)
  have ae:B.readL (capLevi a G χ)=ᵐ[B.paramVolume] 0:=ns.mono fun x no=>by simp [PatchBank.readL,capLevi,levi_off no]
  have be:B.readL (slopeFlux a G χ)=ᵐ[B.paramVolume] 0:=ns.mono fun x no=>by simp [PatchBank.readL,slopeFlux,flux_off no]
  simp [CutPL,integrable_congr ae,integrable_congr be,integral_congr_ae ae,integral_congr_ae be]
theorem cut_pl_locality (B:PatchBank F S){χ:PhysPlane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)
    (loc:∀p∈tsupport χ,∃U:Set PhysPlane,U∈𝓝 p∧∀ψ:PhysPlane→ℝ,ContDiff ℝ 2 ψ→tsupport ψ⊆U→∀a:ℝ,CutPL B G a ψ):
    ∀a:ℝ,CutPL B G a χ:=by
  choose U nb eq using fun x:tsupport χ=>loc x.val x.property
  obtain ⟨J,ρ,ok,one⟩:=physical_partition hc U nb
  let f(i:J)(q:PhysPlane):ℝ:=χ q*ρ i q
  have fc(i:J):ContDiff ℝ 2 (f i):=sc.mul (ok i).1
  have total:(fun q=>∑i,f i q)=χ:=by
    ext q;change (∑i:J,χ q*ρ i q)=χ q;rw [←Finset.mul_sum];by_cases inside:q∈tsupport χ
    · rw [(one q inside).eq_of_nhds,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport inside,zero_mul]
  intro a;have sj(i:J):CutPL B G a (f i):=eq i.val (f i) (fc i) (tsupport_mul_subset_right.trans (ok i).2.2.1) a
  have L:B.readL (capLevi a G χ)=fun x=>∑i,B.readL (capLevi a G (f i)) x:=by
    ext x;unfold PatchBank.readL capLevi
    rw [←congrArg (fun b:PhysPlane→ℝ=>curveLevi b (B.point x) (B.vel x)) total,curveLevi_sum f fc,Finset.mul_sum]
  have H:B.readL (slopeFlux a G χ)=fun x=>∑i,B.readL (slopeFlux a G (f i)) x:=by
    ext x;unfold PatchBank.readL slopeFlux ambientFlux
    rw [←congrArg (fun b:PhysPlane→ℝ=>fderiv ℝ b (B.point x)) total,fderiv_fun_sum (fun i _=>(fc i).differentiable (by decide) _)];simp [Finset.mul_sum]
  refine ⟨L ▸ integrable_finsetSum _ (fun i _=>(sj i).1),H ▸ integrable_finsetSum _ (fun i _=>(sj i).2.1),?_⟩
  rw [L,H,integral_finsetSum _ (fun i _=>(sj i).1),integral_finsetSum _ (fun i _=>(sj i).2.1),←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _=>(sj i).2.2)
theorem global_physical_cut (op:IsOpen U)(an:AnalyticOnNhd ℂ F U)(ag:AnalyticOnNhd ℂ G U)
    (active:∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)(B:PatchBank F (regularCurve F U)){χ:PhysPlane→ℝ}
    (sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(support:tsupport χ⊆U):∀a:ℝ,CutPL B G a χ:=by
  apply cut_pl_locality B sc hc;intro p pm;have pu:=support pm;by_cases h:F p=0
  · obtain ⟨A⟩:=full_point_normalization (an p pu) h (active p pu h)
    have all:allRegular F (regularCurve F U) p:=by
      filter_upwards [op.mem_nhds pu] with q qm;exact fun z s=>⟨qm,z,s⟩
    obtain ⟨O,oo,om,pl⟩:=local_physical_cut A B all (ag p pu)
    exact ⟨O,oo.mem_nhds om,pl⟩
  · have m:{q|F q≠0}∈𝓝 p:=(an p pu).continuousAt.eventually_ne h
    exact ⟨_,m,fun _ _ ss a=>B.off_zero_cut (fun _ v=>v) ss a⟩
end EAC.ResultI.Weighted15.Divisor16
end
