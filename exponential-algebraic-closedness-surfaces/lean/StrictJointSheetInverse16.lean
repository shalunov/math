module
public import StrictImaginaryMinor16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Phase15
variable {d:ℕ}
def replacement (g:Vec (d+1)→Vec d)(z:Vec (d+1)):Vec (d+1):=Fin.cons (z 0) (g z)
theorem replacement_zero (g:Vec (d+1)→Vec d)(z:Vec (d+1)):replacement g z 0=z 0:=rfl
theorem replacement_tail (g:Vec (d+1)→Vec d)(z:Vec (d+1)):Fin.tail (replacement g z)=g z:=rfl

theorem replacement_analytic {g:Vec (d+1)→Vec d}{p:Vec (d+1)}(an:AnalyticAt ℂ g p):
    AnalyticAt ℂ (replacement g) p:=by
  apply AnalyticAt.pi;intro i;cases i using Fin.cases with
  | zero=>exact (ContinuousLinearMap.proj (R:=ℂ) 0).analyticAt p
  | succ j=>exact ((ContinuousLinearMap.proj (R:=ℂ) j).analyticAt _).comp an

theorem replacement_inj {g:Vec (d+1)→Vec d}{x:Vec d}
    (an:AnalyticAt ℂ g (boundaryInclusion d x))
    (inj:Function.Injective (fderiv ℂ (g∘boundaryInclusion d) x)):
    Function.Injective (fderiv ℂ (replacement g) (boundaryInclusion d x)):=by
  let p:=boundaryInclusion d x
  let h:=replacement g
  let R:=fderiv ℂ h p
  have dh:HasFDerivAt h R p:=(replacement_analytic an).differentiableAt.hasFDerivAt
  let head:Vec (d+1)→L[ℂ]ℂ:=ContinuousLinearMap.proj 0
  have front:head.comp R=head:=(head.hasFDerivAt.comp p dh).unique head.hasFDerivAt
  have back:(tailMap d).comp R=fderiv ℂ g p:=((tailMap d).hasFDerivAt.comp p dh).unique an.differentiableAt.hasFDerivAt
  have side:fderiv ℂ (g∘boundaryInclusion d) x=(fderiv ℂ g p).comp (boundaryInclusion d):=
    (an.differentiableAt.hasFDerivAt.comp x (boundaryInclusion d).hasFDerivAt).fderiv
  apply (injective_iff_map_eq_zero R.toLinearMap).mpr
  intro z hz;change R z=0 at hz
  have z0:z 0=0:=by
    change head z=0;rw [←front,ContinuousLinearMap.comp_apply,hz,map_zero]
  have zt:boundaryInclusion d (Fin.tail z)=z:=by
    funext k;cases k using Fin.cases with
    | zero=>exact (boundaryInclusion_head ..).trans z0.symm
    | succ j=>exact boundaryInclusion_tail .. 
  have dead:Fin.tail z=0:=by
    apply inj;rw [map_zero,side,ContinuousLinearMap.comp_apply,zt,←back,ContinuousLinearMap.comp_apply,hz,map_zero]
  rw [←zt,dead,map_zero]

theorem real_face_param {f:Vec d→Vec d}{x:WeightCone d}(an:AnalyticAt ℂ f (imagCenter x))
    (pure:∀ᶠy in 𝓝 x,realVector (f (imagCenter y))=0)
    (inj:Function.Injective (realInput (fderiv ℂ f (imagCenter x)))):
    ∃v:WeightCone d, f (imagCenter x)=imagCenter v ∧
    ∃h:WeightCone d→WeightCone d,AnalyticAt ℝ h v ∧ h v=x ∧
      ∀ᶠw in 𝓝 v,f (imagCenter (h w))=imagCenter w:=by
  let t:=fun y:WeightCone d=>ImagRead d (f (imagCenter y))
  let D:=fderiv ℂ f (imagCenter x)
  have td:HasFDerivAt t ((ImagRead d).comp ((D.restrictScalars ℝ).comp (ImagLift d))) x:=
    (ImagRead d).hasFDerivAt.comp x ((an.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x (ImagLift d).hasFDerivAt)
  have ta:AnalyticAt ℝ t x:=((ImagRead d).analyticAt _).comp ((an.restrictScalars (𝕜:=ℝ)).comp ((ImagLift d).analyticAt x))
  have ti:Function.Injective (fderiv ℝ t x):=by
    rw [td.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro y eq
    apply inj;rw [map_zero];funext i
    have s:=congrFun eq i;change (D (imagCenter y) i).im=0 at s
    rw [CLM_imag] at s
    simpa [realInput,realVector,Pi.smul_apply,smul_eq_mul,Complex.mul_im] using s
  have factor:∀ᶠy in 𝓝 x,f (imagCenter y)=imagCenter (t y):=by
    filter_upwards [pure] with y py;funext j;apply Complex.ext
    · simpa [realVector,imagCenter,imagScalar] using congrFun py j
    · simp [t,ImagRead,imagCenter,imagScalar]
  obtain ⟨h,ha,left,right⟩:=analytic_inverse_germ ta ti
  have hv:h (t x)=x:=left.self_of_nhds
  refine ⟨t x,factor.self_of_nhds,h,ha,hv,?_⟩
  have cont:Tendsto h (𝓝 (t x)) (𝓝 x):=by simpa only [hv] using ha.continuousAt.tendsto
  filter_upwards [cont.eventually factor,right] with w f r;rw [f,r]

/-- True joint holomorphic coordinate inverse, preserving time, with an
actual imaginary inverse to the entire central imaginary parameter patch. -/
theorem physical_inverse {g:Vec (d+1)→Vec d}{x:WeightCone d}(an:AnalyticAt ℂ g (center x))
    (pure:∀ᶠy in 𝓝 x,realVector (g (center y))=0)
    (inj:Function.Injective (realInput (fderiv ℂ (g∘boundaryInclusion d) (imagCenter x)))):
    ∃v:WeightCone d, replacement g (center x)=center v ∧
    ∃G:Vec (d+1)→Vec (d+1),AnalyticAt ℂ G (center v) ∧ G (center v)=center x ∧
      (∀ᶠw in 𝓝 (center v),replacement g (G w)=w ∧ G w 0=w 0) ∧
      (∀ᶠz in 𝓝 (center x),G (replacement g z)=z) ∧
      ∃h:WeightCone d→WeightCone d,AnalyticAt ℝ h v ∧ h v=x ∧ ∀ᶠw in 𝓝 v,G (center w)=center (h w):=by
  let f:=g∘boundaryInclusion d
  have af:AnalyticAt ℂ f (imagCenter x) := (show AnalyticAt ℂ g (boundaryInclusion d (imagCenter x)) from an).comp ((boundaryInclusion d).analyticAt (imagCenter x))
  obtain ⟨v,atv,h,ha,hv,real⟩:=real_face_param af pure inj
  have ci:=complex_inj (re_center_deriv af pure) inj
  obtain ⟨G,ga,left,right⟩:=analytic_inverse_germ (replacement_analytic an) (replacement_inj an ci)
  have eq:replacement g (center x)=center v:=by
    funext i;cases i using Fin.cases with
    | zero=>rfl
    | succ j=>exact congrFun atv j
  rw [eq] at ga right
  refine ⟨v,eq,G,ga,eq ▸ left.self_of_nhds,right.mono (fun w rw=>⟨rw,congrFun rw 0⟩),left,h,ha,hv,?_⟩
  have hc:Tendsto h (𝓝 v) (𝓝 x):=hv ▸ ha.continuousAt.tendsto
  filter_upwards [(centers_cont.continuousAt.tendsto.comp hc).eventually left,real] with w l r
  have id:replacement g (center (h w))=center w:=by
    funext i;cases i using Fin.cases with
    | zero=>rfl
    | succ j=>exact congrFun r j
  change G (replacement g (center (h w)))=center (h w) at l; rwa [id] at l
end EAC.ResultI.StrictCone.OrdLift16
end
