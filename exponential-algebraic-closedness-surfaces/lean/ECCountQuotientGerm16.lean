module
public import StrictFrozenWedge16
public import StrictCurveLogGerm16
public import StrictAnalyticImplicit14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix Module
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}
def quotientGerm (N:Matrix (Fin d) (Fin n) ℝ) (g:Vec d→Vec n)(t z:Vec d):Vec d :=
  (N.map (algebraMap ℝ ℂ)).mulVec (fun i=>Complex.log ((g t i)⁻¹*g z i))

theorem quotientGerm_real (N:Matrix (Fin d) (Fin n) ℝ) (g:Vec d→Vec n) {t z:Vec d}
    (ht:Torus (g t)) (hz:Torus (g z)):realVector (quotientGerm N g t z)=N.mulVec (logvec (g z))-N.mulVec (logvec (g t)):=by
  funext j
  simp only [realVector,quotientGerm,Matrix.mulVec,dotProduct,logvec,Pi.sub_apply,Matrix.map_apply,Complex.re_sum,Complex.mul_re,Complex.log_re,norm_mul,norm_inv,Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr (ht _))) (norm_ne_zero_iff.mpr (hz _)),Real.log_inv]
  simp only [←Finset.sum_sub_distrib,←mul_sub]
  apply Finset.sum_congr rfl;intro i _
  change (N j i) * (-(Real.log _) + Real.log _) - 0 * _ = (N j i) * (Real.log _ - Real.log _)
  ring

theorem quotientGerm_analytic (N:Matrix (Fin d) (Fin n) ℝ)(g:Vec d→Vec n){t:Vec d}
    (an:AnalyticAt ℂ g t)(ht:Torus (g t)):
    AnalyticAt ℂ (quotientGerm N g t) t ∧
    fderiv ℂ (quotientGerm N g t) t=(N.map (algebraMap ℝ ℂ)).mulVecLin.toContinuousLinearMap.comp (torusDifferential (fun i z=>g z i) t):=by
  let h(z:Vec d)(i:Fin n):=Complex.log ((g t i)⁻¹*g z i)
  have aa(i):AnalyticAt ℂ (fun z=>(g t i)⁻¹*g z i) t:=analyticAt_const.mul (analyticAt_pi_iff.mp an i)
  have slit(i): (g t i)⁻¹*g t i∈Complex.slitPlane:=by simp [ht i]
  have ah:AnalyticAt ℂ h t:=analyticAt_pi_iff.mpr (fun i=> (aa i).clog (slit i))
  have dh:HasFDerivAt h (torusDifferential (fun i z=>g z i) t) t:=by
    apply hasFDerivAt_pi.mpr;intro i
    have di:=(((analyticAt_pi_iff.mp an i).differentiableAt.hasFDerivAt.const_smul (g t i)⁻¹).clog (slit i))
    simpa [h,torusDifferential,ht i] using di
  let M:Vec n→L[ℂ]Vec d:=(N.map (algebraMap ℝ ℂ)).mulVecLin.toContinuousLinearMap
  exact ⟨(M.analyticAt _).comp ah,(M.hasFDerivAt.comp t dh).fderiv⟩

theorem full_logarithmic_chart (N:Matrix (Fin d) (Fin n) ℝ) (g:Vec d→Vec n) (t:Vec d)
    (an:AnalyticAt ℂ g t)(ht:Torus (g t))(wed:invariantForm (N.map (algebraMap ℝ ℂ)) (fun i z=>g z i) t axis≠0):
    ∃h:Vec d→Vec d,AnalyticAt ℂ h 0 ∧ h 0=t ∧ ∀ᶠz in 𝓝 (0:Vec d),quotientGerm N g t (h z)=z:=by
  obtain ⟨af,der⟩:=quotientGerm_analytic N g an ht
  let L:=fderiv ℂ (quotientGerm N g t) t
  let M:=LinearMap.toMatrix' L.toLinearMap
  have conv:M.transpose.det=invariantForm (N.map (algebraMap ℝ ℂ)) (fun i z=>g z i) t axis:=by
    change _=det (fun i=>((N.map (algebraMap ℝ ℂ)).mulVecLin.toContinuousLinearMap.comp (torusDifferential (fun j z=>g z j) t)) (axis i))
    apply congrArg Matrix.det; ext i j
    simp only [M,L,Matrix.transpose_apply,LinearMap.toMatrix'_apply,der,axis]
    rfl
  have detn:M.det≠0:=by rw [←Matrix.det_transpose,conv];exact wed
  have inj:Function.Injective M.mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr detn))
  have eq: M.mulVec=L:=funext (fun z=>LinearMap.toMatrix'_mulVec _ _)
  obtain ⟨h,ah,left,right⟩:=analytic_inverse_germ af (eq ▸ inj)
  have zero:quotientGerm N g t t=0:=by ext i;simp [quotientGerm,fun j=>inv_mul_cancel₀ (ht j),Matrix.mulVec,dotProduct]
  rw [zero] at ah right
  exact ⟨h,ah,zero ▸ left.self_of_nhds,right⟩
end EAC.ResultI.Phase15
end
