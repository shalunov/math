module
public import StrictCrossingCurrent15
public import StrictTransitionIntegrals15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {I:Type} [Fintype I] {d n:ℕ}
theorem dZ_sum_zero (f:I→Vec d→ℂ) (x v:Vec d) (c:ℂ)
    (df:∀i,DifferentiableAt ℝ (f i) x) (total:(fun t=>∑i,f i t)=ᶠ[𝓝 x](fun _=>c)):
    ∑i,dZ (f i) x v=0 := by
  have eq:=total.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_fun_sum (fun i _=>df i),show fderiv ℝ (fun _:Vec d=>c) x=0 from fderiv_const_apply _] at eq
  have van (w:Vec d):∑i,fderiv ℝ (f i) x w=0:=by
    have h:=congrArg (fun L:Vec d→L[ℝ]ℂ=>L w) eq
    simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.zero_apply] using h
  simp only [dZ,←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,van,mul_zero,sub_zero,zero_div]

theorem flux_sum_zero (f:I→Vec (d+1)→ℂ) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (g:Fin n→Vec (d+1)→ℂ)
    (x:Vec (d+1)) (c:ℂ) (df:∀i,DifferentiableAt ℝ (f i) x) (total:(fun t=>∑i,f i t)=ᶠ[𝓝 x](fun _=>c)):
    ∑i,testedFlux (f i) P g x=0 := by
  unfold testedFlux;rw [Finset.sum_comm]
  apply Finset.sum_eq_zero;intro j _
  rw [←Finset.sum_mul,←Finset.mul_sum,dZ_sum_zero f x (axis j) c df total,mul_zero,zero_mul]

/-- The overlap change of variables simultaneously transports the integral
and its Bochner integrability. This matters because a bare equality of Lean
integrals can be vacuous for non-integrable functions. -/
theorem density_transfer {s:Set (Vec (d+1))} (ms:MeasurableSet s)
    (φ:Vec (d+1)→Vec (d+1)) (inj:InjOn φ s) (df:∀x∈s,DifferentiableAt ℂ φ x)
    (A B:Vec (d+1)→ℂ) (eq:∀x∈s,B x=(‖(fderiv ℂ φ x).det‖^2:ℝ)*A (φ x)) :
    (IntegrableOn A (φ '' s) ↔ IntegrableOn B s) ∧
    (∫y in φ '' s,A y)=(∫x in s,B x) := by
  let F:=fun x=>(fderiv ℂ φ x).restrictScalars ℝ
  have der (x) (hx:x∈s):HasFDerivWithinAt φ (F x) s x:=
    ((df x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have aee:(fun x=>|(F x).det| • A (φ x))=ᵐ[volume.restrict s] B := by
    filter_upwards [ae_restrict_mem ms] with x hx
    rw [eq x hx,show |(F x).det|=‖(fderiv ℂ φ x).det‖^2 from normSq_real_det _,Complex.real_smul]
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms der inj A).trans (integrable_congr aee),
    (integral_image_eq_integral_abs_det_fderiv_smul volume ms der inj A).trans (integral_congr_ae aee)⟩
end EAC.ResultI.StrictCone.Atlas15
end
