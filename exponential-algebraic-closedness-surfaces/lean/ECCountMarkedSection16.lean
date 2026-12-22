module
public import ECCountComponentMarks16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
variable {n d:ℕ}
theorem AngleSupply.normal_marked {A:Set (Point n)}(N:Space n→L[ℝ]Space d)
    (cloud:AngleSupply A (LinearMap.toMatrix' N.toLinearMap))(model:Model A d)(fixed:∀p∈A,p.1=0)
    {J:Type}[Fintype J](f:J→Vec n→ℂ)(fp:∀j,Poly (f j))(fl:∀j,∃p∈A,f j p.2≠0)(r:Space d):
    ∃g:Vec d→Vec n,AnalyticAt ℂ g 0 ∧N (realVector (g 0))=r ∧
      (∀ᶠu in 𝓝 (0:Vec d),(0,expo (g u))∈A ∧(∀j,f j (expo (g u))≠0) ∧extendReal N.toLinearMap (g u-g 0)=u):=by
  let M:=LinearMap.toMatrix' N.toLinearMap
  have e:M.mulVecLin=N.toLinearMap:=by apply LinearMap.ext;intro z;exact LinearMap.toMatrix'_mulVec N.toLinearMap z
  obtain ⟨H,v,an,real,inj,good⟩:=cloud.marked model fixed f fp fl r
  rw [show (LinearMap.toMatrix' N.toLinearMap).mulVecLin=N.toLinearMap from e] at inj
  let F:=extendReal N.toLinearMap∘H
  have fa:AnalyticAt ℂ F v:=((extendReal _).analyticAt _).comp an
  obtain ⟨h,ah,left,right⟩:=analytic_inverse_germ fa inj
  let s (z:Vec d):=F v+z
  have sv:s 0=F v:=add_zero _
  have ch:AnalyticAt ℂ (h∘s) 0:=ah.comp_of_eq (analyticAt_const.add analyticAt_id) sv
  have at0:(h∘s) 0=v:=by rw [Function.comp_apply,sv];exact left.self_of_nhds
  refine ⟨H∘h∘s,an.comp_of_eq ch at0,?_,?_⟩
  · change N (realVector (H ((h∘s) 0)))=r
    rw [at0];exact (LinearMap.toMatrix'_mulVec N.toLinearMap (realVector (H v))).symm.trans real
  have ok:=(at0 ▸ ch.continuousAt.tendsto).eventually good
  have cs:ContinuousAt s 0:=continuous_const.continuousAt.add continuousAt_id
  have rt:∀ᶠz in 𝓝 (0:Vec d),F ((h∘s) z)=s z:=(sv ▸ cs.tendsto).eventually right
  filter_upwards [ok,rt] with z oz rz
  refine ⟨oz.1,oz.2,?_⟩
  change extendReal N.toLinearMap (H ((h∘s) z)-H ((h∘s) 0))=z
  rw [map_sub,at0];change F ((h∘s) z)-F v=z;rw [rz];exact add_sub_cancel_left _ _

theorem expo_analytic (x:Vec n):AnalyticAt ℂ (expo (n:=n)) x:=
  analyticAt_pi_iff.mpr fun i=>((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt x).cexp
theorem expo_inj_diff (x:Vec n):Function.Injective (fderiv ℂ expo x):=by
  have diff:= (expo_analytic x).differentiableAt
  intro u v eq;funext i
  let p:=ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i
  have same: p.comp (fderiv ℂ expo x) = Complex.exp (x i) • p:=
    (p.hasFDerivAt.comp x diff.hasFDerivAt).unique p.hasFDerivAt.cexp
  have val(w:Vec n):p (fderiv ℂ expo x w)=Complex.exp (x i)*w i:=DFunLike.congr_fun same w
  exact (mul_left_cancel₀ (Complex.exp_ne_zero _)) ((val u).symm.trans ((congrArg p eq).trans (val v)))
end EAC.ResultI.Phase15
end


