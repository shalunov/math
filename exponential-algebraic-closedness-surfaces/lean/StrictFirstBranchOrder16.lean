module
public import StrictPhysicalPointOrder16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}
theorem FullSmoothAt.branch_order_equal (s:FullSmoothAt F G p)(A:PointNormalization F p)(i:Fin A.atlas.size):
    analyticOrderAt (G∘A.branch i) 0=analyticOrderAt (G∘s.γ) (s.τ p):=by
  let e:=framedHomeo p A.dir A.nonzero
  have ctr:e (0,0)=p:=by change lineFrame p A.dir (0,0)=p;simp [lineFrame]
  have ae:AnalyticAt ℂ e (0,0):=lineFrame_analytic ..
  have tend:Tendsto e (𝓝 (0,0)) (𝓝 p):=by rw [←ctr];exact ae.continuousAt
  let τ':=s.τ∘e
  let γ':=e.symm∘s.γ
  have te:τ' (0,0)=s.τ p:=congrArg s.τ ctr
  have T:AnalyticAt ℂ τ' (0,0):=s.coord.comp_of_eq ae ctr
  have glob:∀ᶠu in 𝓝 (0,0),(F∘e) u=0→γ' (τ' u)=u:=by
    filter_upwards [tend.eventually s.inverse] with u g van;change e.symm (s.γ (s.τ (e u)))=u
    rw [g van,e.symm_apply_apply]
  have gc:(G∘e)∘γ'=G∘s.γ:=by funext t;change G (e (e.symm (s.γ t)))=_;rw [e.apply_symm_apply];rfl
  have eq:=order_on_smooth_graph A.atlas i γ' τ' T glob (G∘e) (by rw [gc,te];exact s.test)
  rw [gc,te] at eq
  exact eq
end EAC.ResultI.Weighted15.Divisor16
end

