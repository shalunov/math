module
public import StrictClosedLogForms15
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n r : ℕ}

theorem invariantForm_differentiableAt (P : Matrix (Fin r) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (p : Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) p) (nz : ∀ i, g i p ≠ 0) :
    DifferentiableAt ℂ (invariantForm P g) p := by
  obtain ⟨h,ha,ht⟩ := torusDifferential_local g p an nz
  let Q := P.mulVecLin.toContinuousLinearMap
  let b := Q ∘ h
  have ab : AnalyticAt ℂ b p := Q.analyticAt _ |>.comp ha
  have eq : invariantForm P g =ᶠ[𝓝 p] fun x => (stdVolume r).compContinuousLinearMap (fderiv ℂ b x) := by
    filter_upwards [ht] with x hx
    rw [(Q.hasFDerivAt.comp x hx).fderiv]; rfl
  apply DifferentiableAt.congr_of_eventuallyEq _ eq
  exact (differentiableAt_const _).continuousAlternatingMapCompContinuousLinearMap
    ab.fderiv.differentiableAt

theorem invariantCoefficient_holomorphic (P : Matrix (Fin r) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (p : Vec d) (v : Fin r → Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) p) (nz : ∀ i, g i p ≠ 0) :
    DifferentiableAt ℂ (fun x => invariantForm P g x v) p :=
  (ContinuousAlternatingMap.apply ℂ _ ℂ v).differentiableAt.comp p
    (invariantForm_differentiableAt P g p an nz)

/-- Cofactor divergence in arbitrary constant complex directions. -/
theorem log_cofactor_divergence (P : Matrix (Fin r) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (p : Vec d) (v : Fin (r+1) → Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) p) (nz : ∀ i, g i p ≠ 0) :
    ∑ j, (-1 : ℂ)^j.val * fderiv ℂ (fun x => invariantForm P g x (j.removeNth v)) p (v j) = 0 := by
  have eq := congrArg (fun A : Vec d [⋀^Fin (r+1)]→L[ℂ] ℂ => A v)
    (invariantForm_closed P g p an nz)
  change extDeriv (invariantForm P g) p v = 0 at eq
  simpa [extDeriv_apply (invariantForm_differentiableAt P g p an nz)] using eq

/-- Relation between the cofactors and the full volume: expansion along the
first logarithmic quotient row. -/
theorem log_cofactor_expansion (P : Matrix (Fin (r+1)) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (p : Vec d) (v : Fin (r+1) → Vec d) :
    invariantForm P g p v = ∑ j, (-1 : ℂ)^j.val *
      (∑ i, P 0 i * (fderiv ℂ (g i) p (v j) / g i p)) *
      invariantForm (fun a i => P a.succ i) g p (j.removeNth v) := by
  let A : Matrix (Fin (r+1)) (Fin (r+1)) ℂ := fun a b => ∑ i, P b i * (fderiv ℂ (g i) p (v a) / g i p)
  rw [invariantForm_apply]
  change A.det = _
  rw [Matrix.det_succ_column_zero A]
  apply Finset.sum_congr rfl
  intro j hj
  let B : Matrix (Fin r) (Fin n) ℂ := fun a i => P a.succ i
  apply congrArg (fun z => (-1 : ℂ)^j.val * A j 0 * z)
  exact (invariantForm_apply B g p (j.removeNth v)).symm

end EAC.ResultI.StrictCone
end
