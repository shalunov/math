module
public import StrictPhysicalGraphChart16
public import WeightedSmoothUnique16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}
structure FullSmoothAt (F G:PhysPlane→ℂ)(p:PhysPlane) where
  γ:ℂ→PhysPlane
  τ:PhysPlane→ℂ
  coord:AnalyticAt ℂ τ p
  chart:AnalyticAt ℂ γ (τ p)
  inverse:∀ᶠu in 𝓝 p,F u=0→γ (τ u)=u
  vanish:F p=0
  hol:AnalyticAt ℂ F p
  test:AnalyticAt ℂ (G∘γ) (τ p)
theorem FullSmoothAt.nonident (s:FullSmoothAt F G p):¬F=ᶠ[𝓝 p] 0:=active_graph s.chart s.coord s.inverse
theorem FullSmoothAt.order (s:FullSmoothAt F G p)(A:PointNormalization F p)(i:Fin A.atlas.size)(positive:0<fullMass F G p):
    analyticOrderAt (G∘A.branch i) 0=(fullMass F G p:ℕ∞):=by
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
  change analyticOrderAt ((G∘e)∘A.atlas.φ i) 0=_
  rw [eq]
  have full:=full_point_normalization s.hol s.vanish s.nonident
  have count:fullMass F G p=(analyticOrderAt (G∘s.γ) (s.τ p)).toNat:=by
    rw [fullMass,dif_pos full];exact full.some.toPointNormalization.smooth_mass_eq _ _ s.coord s.inverse G s.test
  have finite:analyticOrderAt (G∘s.γ) (s.τ p)≠⊤:=by
    intro bad;rw [count,bad] at positive;exact (Nat.lt_irrefl 0) positive
  rw [count,ENat.coe_toNat finite]
end EAC.ResultI.Weighted15.Divisor16
end
