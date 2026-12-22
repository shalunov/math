module
public import WeightedPhysicalFullGerm16
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:PhysPlane→ℂ}{b c:ℂ}
theorem DiscAtlas.punctured_chart (A:DiscAtlas F b c)(i:Fin A.size){t:ℂ}
    (m:t∈rootDisc A.h (A.e i) \ {0})(intV:(A.φ i t).2∈ball c A.R):
    ∃τ:PhysPlane→ℂ,τ (A.φ i t)=t ∧ AnalyticAt ℂ τ (A.φ i t) ∧
      (∀ᶠu in 𝓝 t,τ (A.φ i u)=u) ∧∀ᶠq in 𝓝 (A.φ i t),F q=0→A.φ i (τ q)=q:=by
  let f:ℂ→ℂ:=fun z=>b+z^(A.e i)
  have a:AnalyticAt ℂ f t:=analyticAt_const.add (analyticAt_id.pow _)
  have df:deriv f t=(A.e i:ℂ)*t^(A.e i-1):=by
    simpa [f] using ((hasDerivAt_pow (A.e i) t).const_add b).deriv
  have dn:deriv f t≠0:=by rw [df];exact mul_ne_zero (Nat.cast_ne_zero.mpr (A.epos i).ne') (pow_ne_zero _ (show t≠0 from m.2))
  let h:=a.hasStrictDerivAt.localInverse f _ t dn
  have inv:∀ᶠz in 𝓝 t,h (f z)=z:=a.hasStrictDerivAt.eventually_left_inverse dn
  let τ:PhysPlane→ℂ:=h ∘ Prod.fst
  have hfree:AnalyticAt ℂ h ((A.φ i t).1):=a.analyticAt_localInverse dn
  have hτ:AnalyticAt ℂ τ (A.φ i t):=hfree.comp_of_eq (analyticAt_fst (p:=(A.φ i t))) rfl
  refine ⟨τ,inv.self_of_nhds,hτ,inv,?_⟩
  obtain ⟨N,sub,no,nt⟩:=_root_.mem_nhds_iff.mp inv
  have side:∀ᶠq in 𝓝 (A.φ i t),q.2∈ball c A.R:=
    continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds intV)
  filter_upwards [A.local_inverse i m no nt,side] with q read iq
  intro z;obtain ⟨u,um,hit⟩:=read (ball_subset_closedBall iq) z
  have e:h (f u)=u:=sub um
  have eq:τ (A.φ i u)=u:=e
  rw [←hit,eq]
theorem FullPointNormalization.punctured_chart {F:PhysPlane→ℂ}{p:PhysPlane}(A:FullPointNormalization F p)
    (i:Fin A.atlas.size){t:ℂ}(m:t∈rootDisc A.atlas.h (A.atlas.e i) \ {0})(intV:(A.atlas.φ i t).2∈ball 0 A.atlas.R):
    ∃τ:PhysPlane→ℂ,τ (A.branch i t)=t ∧ AnalyticAt ℂ τ (A.branch i t) ∧
      (∀ᶠu in 𝓝 t,τ (A.branch i u)=u) ∧∀ᶠq in 𝓝 (A.branch i t),F q=0→A.branch i (τ q)=q:=by
  let e:=framedHomeo p A.dir A.nonzero
  have read:e.symm (A.branch i t)=A.atlas.φ i t:=e.symm_apply_apply _
  obtain ⟨τ,ctr,an,left,right⟩:=A.atlas.punctured_chart i m intV
  refine ⟨τ ∘ e.symm,by change τ (e.symm (A.branch i t))=t;rw [read,ctr],
    an.comp_of_eq (unframe_analytic ..) read,?_,?_⟩
  · filter_upwards [left] with z eq;change τ (e.symm (e (A.atlas.φ i z)))=z;rw [e.symm_apply_apply];exact eq
  · have tend:Tendsto e.symm (𝓝 (A.branch i t)) (𝓝 (A.atlas.φ i t)):=by simpa only [read] using (e.symm.continuous.continuousAt (x:=A.branch i t)).tendsto
    filter_upwards [tend.eventually right] with q rr;intro fq
    have h:=rr (by change F (e (e.symm q))=0;simpa using fq)
    exact (congrArg e h).trans (e.apply_symm_apply q)
end EAC.ResultI.Weighted15.Divisor16
end
