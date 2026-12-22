module
public import WeightedLocalGreen16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:PhysPlane→ℂ}{U S:Set PhysPlane}
theorem global_green (op:IsOpen U)(an:AnalyticOnNhd ℂ F U)(active:∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)
    (B:PatchBank F (regularCurve F U)){χ u:PhysPlane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(ss:tsupport χ⊆U)
    (uc:ContDiff ℝ 2 u):Green B u χ:=by
  have loc(p)(pm:p∈tsupport χ):∃O:Set PhysPlane,O∈𝓝 p∧∀ψ:PhysPlane→ℝ,ContDiff ℝ 2 ψ→tsupport ψ⊆O→Green B u ψ:=by
    have pu:=ss pm;by_cases fp:F p=0
    · obtain ⟨A⟩:=full_point_normalization (an p pu) fp (active p pu fp)
      have all:allRegular F (regularCurve F U) p:=by filter_upwards [op.mem_nhds pu] with q qm;exact fun z s=>⟨qm,z,s⟩
      obtain ⟨O,oo,om,eq⟩:=local_green A B all u uc;exact ⟨O,oo.mem_nhds om,eq⟩
    · refine ⟨{q|F q≠0},(an p pu).continuousAt.eventually_ne fp,?_⟩
      intro ψ _ s;have ns:∀ᵐx ∂B.paramVolume,B.point x∉tsupport ψ:=by
        filter_upwards [B.volume_mem] with x xm;exact fun v=>s v (((B.C x.1).reads x.2 xm.1).1)
      have L:B.readL (pairLevi u ψ)=ᵐ[B.paramVolume] 0:=ns.mono fun x no=>by simp [PatchBank.readL,pairLevi,levi_off no]
      have H:B.readL (pairLevi ψ u)=ᵐ[B.paramVolume] 0:=ns.mono fun x no=>by simp [PatchBank.readL,pairLevi,image_eq_zero_of_notMem_tsupport no]
      simp [Green,integrable_congr L,integrable_congr H,integral_congr_ae L,integral_congr_ae H]
  choose O nb eq using fun p:tsupport χ=>loc p.val p.property
  obtain ⟨J,ρ,ok,one⟩:=physical_partition hc O nb
  let f(i:J)(q:PhysPlane):ℝ:=χ q*ρ i q
  have fc(i:J):ContDiff ℝ 2 (f i):=sc.mul (ok i).1
  have total:(fun q=>∑i,f i q)=χ:=by
    ext q;change (∑i:J,χ q*ρ i q)=χ q;rw [←Finset.mul_sum];by_cases inside:q∈tsupport χ
    · rw [(one q inside).eq_of_nhds,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport inside,zero_mul]
  have sj(i:J):Green B u (f i):=eq i.val (f i) (fc i) (tsupport_mul_subset_right.trans (ok i).2.2.1)
  have L:B.readL (pairLevi u χ)=fun x=>∑i,B.readL (pairLevi u (f i)) x:=by
    ext x;unfold PatchBank.readL pairLevi
    rw [←congrArg (fun b:PhysPlane→ℝ=>curveLevi b (B.point x) (B.vel x)) total,curveLevi_sum f fc,Finset.mul_sum]
  have H:B.readL (pairLevi χ u)=fun x=>∑i,B.readL (pairLevi (f i) u) x:=by
    ext x;unfold PatchBank.readL pairLevi
    rw [←congrFun total (B.point x),Finset.sum_mul]
  refine ⟨L ▸ integrable_finsetSum _ (fun i _=>(sj i).1),H ▸ integrable_finsetSum _ (fun i _=>(sj i).2.1),?_⟩
  rw [L,H,integral_finsetSum _ (fun i _=>(sj i).1),integral_finsetSum _ (fun i _=>(sj i).2.1)]
  exact Finset.sum_congr rfl (fun i _=>(sj i).2.2)
end EAC.ResultI.Weighted15.Divisor16
end
