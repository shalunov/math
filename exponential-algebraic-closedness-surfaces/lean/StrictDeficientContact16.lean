module
public import StrictAnalyticImplicit14
public import StrictOrdinaryThree14
public import WeightedHolomorphicStrip15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
open Weighted15
variable {n d k:ℕ}{X:Set (Vec n)}
theorem nonzero_det_dominant {χ:Vec d→Vec n}{p:Vec d}{A:Rows d n}
    (an:AnalyticAt ℂ χ p)(hit:∀ᶠz in 𝓝 p,χ z∈X)(positive:(fderiv ℂ (addMap A ∘ χ) p).det≠0):
    Dominant X (addMap A):=by
  let f:=addMap A ∘ χ
  have ana:AnalyticAt ℂ f p:=by
    have h:=((integralRows A).toContinuousLinearMap.analyticAt _).comp an
    have eq:((integralRows A).toContinuousLinearMap ∘ χ)=f:=funext (fun z=>integralRows_apply A (χ z))
    exact eq ▸ h
  let D:=(fderiv ℂ f p).toLinearMap
  have ij:Function.Injective D:=LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot D).mp ((LinearMap.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr positive)))
  obtain ⟨g,ga,left,right⟩:=analytic_inverse_germ ana ij
  have eq:g (f p)=p:=left.self_of_nhds
  have cont:Tendsto g (𝓝 (f p)) (𝓝 p):=by simpa only [eq] using ga.continuousAt.tendsto
  intro h ph zero z
  obtain ⟨P,hw⟩:=as_polynomial ph
  have loc:(fun z=>eval z P)=ᶠ[𝓝 (f p)] fun _=>0:=by
    filter_upwards [right,cont.eventually hit] with y gy py
    rw [←hw,←gy];exact zero _ py
  exact (hw z).trans ((show AnalyticOnNhd ℂ (fun z:Vec d=>eval z P) univ from fun x _=>polynomial_analytic P x).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ _) loc (mem_univ z))
theorem deficient_det_zero {χ:Vec d→Vec n}{p:Vec d}{A:Rows d n}
    (an:AnalyticAt ℂ χ p)(hit:∀ᶠz in 𝓝 p,χ z∈X)(bad:¬Dominant X (addMap A)):
    detDensity (addMap A ∘ χ) p=0:=by
  have z:(fderiv ℂ (addMap A ∘ χ) p).det=0:=by by_contra ne;exact bad (nonzero_det_dominant an hit ne)
  simp [detDensity,z]
end EAC.ResultI.StrictCone.Ordinary16
end
