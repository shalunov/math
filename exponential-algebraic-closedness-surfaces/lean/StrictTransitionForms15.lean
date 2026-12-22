module
public import StrictCutoffFlux15
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.RingTheory.Complex
public import Mathlib.MeasureTheory.Function.Jacobian
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory LinearMap Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n r s : ℕ}

def complexPart (D : Vec d →L[ℝ] ℂ) : Vec d →L[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • (StrongDual.extendRCLike (𝕜:=ℂ) (Complex.reCLM.comp D) +
    Complex.I • StrongDual.extendRCLike (𝕜:=ℂ) (Complex.imCLM.comp D))

theorem complexPart_apply (D : Vec d →L[ℝ] ℂ) (v : Vec d) :
    complexPart D v = (D v - Complex.I * D (Complex.I • v))/2 := by
  simp only [complexPart,_root_.smul_apply,smul_eq_mul,_root_.add_apply,StrongDual.extendRCLike_apply,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,RCLike.I_to_complex]
  rw [← Complex.re_add_im (D v),← Complex.re_add_im (D (Complex.I • v))]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem dZ_comp_chart (ψ : Vec d → ℂ) (φ : Vec r → Vec d) (x v : Vec r)
    (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℂ φ x) :
    dZ (ψ ∘ φ) x v = dZ ψ (φ x) (fderiv ℂ φ x v) := by
  unfold dZ
  rw [(hψ.hasFDerivAt.comp x (hφ.hasFDerivAt.restrictScalars ℝ)).fderiv]
  change (_ - Complex.I * fderiv ℝ ψ (φ x) (fderiv ℂ φ x (Complex.I • v)))/2 = _
  rw [map_smul]; rfl

theorem top_form_change (ω : Vec d [⋀^Fin d]→L[ℂ] ℂ) (L : Vec d →L[ℂ] Vec d) :
    ω (fun i => L (axis i)) = L.det * ω axis := by
  let B := Pi.basisFun ℂ (Fin d)
  have ea : (B : Fin d → Vec d) = axis := by ext i j; simp [B,axis,Pi.basisFun_apply]
  have h := congrArg (fun f : Vec d [⋀^Fin d]→ₗ[ℂ] ℂ => f (L ∘ B)) (ω.toAlternatingMap.eq_smul_basis_det B)
  change ω (L ∘ B) = ω B * B.det (L.toLinearMap ∘ B) at h
  rw [B.det_comp,Module.Basis.det_self,mul_one,ea,mul_comm] at h
  exact h

theorem invariantForm_pullback (P : Matrix (Fin r) (Fin n) ℂ) (g : Fin n → Vec d → ℂ)
    (φ : Vec s → Vec d) (x : Vec s) (v : Fin r → Vec s)
    (hg : ∀ i, DifferentiableAt ℂ (g i) (φ x)) (hφ : DifferentiableAt ℂ φ x) :
    invariantForm P (fun i => g i ∘ φ) x v = invariantForm P g (φ x) (fun i => fderiv ℂ φ x (v i)) := by
  rw [invariantForm_apply, invariantForm_apply]
  apply congrArg Matrix.det; ext a b
  apply Finset.sum_congr rfl; intro i _
  rw [(hg i |>.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv]
  rfl

theorem normSq_real_det (L : Vec d →L[ℂ] Vec d) :
    |(L.restrictScalars ℝ).det| = ‖L.det‖^2 := by
  change |(L.toLinearMap.restrictScalars ℝ).det| = _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,abs_of_nonneg (sq_nonneg _)]

end EAC.ResultI.StrictCone
end
