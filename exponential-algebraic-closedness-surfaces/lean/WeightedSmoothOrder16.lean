module
public import WeightedActualRawFibre16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Local
variable {p n:ℕ}
theorem iso_of_chart {R:Space p→Space n→Prop}{u:ℂ→Space p}{f:ℂ→ℂ}{q:ℂ→Space n}{c:ℂ}
    (z:Space n→ℂ)(zc:Continuous z)(qc:ContinuousAt q c)
    (left:∀ᶠs in 𝓝 c,z (q s)=s)
    (chart:∀ᶠx in 𝓝 (q c),∀v:ℂ,R (u v) x ↔ x=q (z x) ∧ f (z x)=v)
    (an:AnalyticAt ℂ f c):
    ∀ᶠs in 𝓝 c,deriv f s≠0→isoF R (u (f s)) (q s):=by
  filter_upwards [left,an.eventually_analyticAt,qc.eventually chart.eventually_nhds] with s zs fas nb nz
  have fs:HasStrictDerivAt f (deriv f s) s:=fas.hasStrictDerivAt
  let inv:=fs.localInverse f (deriv f s) s nz
  have iv:∀ᶠx in 𝓝 s,inv (f x)=x:=fs.eventually_left_inverse nz
  have ze:Filter.Tendsto z (𝓝 (q s)) (𝓝 s):=by simpa only [zs] using (zc.continuousAt (x:=q s)).tendsto
  have only:∀ᶠ x in 𝓝 (q s),R (u (f s)) x→x=q s:=by
    filter_upwards [nb,ze.eventually iv] with x hx hix hr
    obtain ⟨xq,val⟩:=(hx _).mp hr
    have e:z x=s:=hix.symm.trans ((congrArg inv val).trans iv.self_of_nhds)
    exact xq.trans (congrArg q e)
  refine ⟨(nb.self_of_nhds _).mpr ⟨(congrArg q zs).symm,congrArg f zs⟩,?_⟩
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp only
  exact ⟨r,rp,fun y hy=>inside ((box_iff rp).mp hy)⟩

theorem smooth_orders {R:Space p→Space n→Prop}(fmt:codedFibres R):
    ∃B:ℕ,∀(I:Type)[Fintype I](m:I→ℕ)(pos:∀i,0<m i)(f:I→ℂ→ℂ)(c:I→ℂ)
      (an:∀i,AnalyticAt ℂ (f i) (c i))(ord:∀i,analyticOrderAt (f i) (c i)=(m i:ℕ∞))
      (q:I→ℂ→Space n)(qc:∀i,ContinuousAt (q i) (c i))(di:Function.Injective (fun i=>q i (c i)))
      (z:I→Space n→ℂ)(zc:∀i,Continuous (z i))(left:∀i,∀ᶠs in 𝓝 (c i),z i (q i s)=s)
      (u:ℂ→Space p)(chart:∀i,∀ᶠx in 𝓝 (q i (c i)),∀v:ℂ,R (u v) x ↔ x=q i (z i x) ∧ f i (z i x)=v),
      ∑i,m i≤B:=by
  classical
  obtain ⟨B,bnd⟩:=original_order_bound fmt
  refine ⟨B,?_⟩;intro I fin m pos f c an ord q qc di z zc left u chart
  let pt:=fun i=>q i (c i)
  obtain ⟨V,vo,sep⟩:=(Set.finite_range pt).t2_separation
  let U (i:I):Set ℂ:={s|q i s∈V (pt i) ∧ z i (q i s)=s ∧ (deriv (f i) s≠0→isoF R (u (f i s)) (q i s))}
  have op(i):U i ∈𝓝 (c i):=( (qc i).eventually ((vo _).2.mem_nhds (vo _).1)).and ((left i).and (iso_of_chart (z i) (zc i) (qc i) (left i) (chart i) (an i)))
  apply bnd I m pos f c an ord U op q _ u (fun i s hs _=>hs.2.2)
  intro i j l hl r hr _ _ eq
  have ij:i=j:=by
    by_contra ne
    have dis:=sep (mem_range_self i) (mem_range_self j) (fun ee=>ne (di ee))
    exact Set.disjoint_left.mp dis hl.1 (eq.symm ▸ hr.1)
  subst j
  exact ⟨rfl,hl.2.1.symm.trans ((congrArg (z i) eq).trans hr.2.1)⟩
end EACJensen16
end
