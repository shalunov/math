module
public import StrictTestedTransition15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ} {μ : Measure (Vec (d+1))} [μ.IsAddHaarMeasure]

/-- Chart transition formula for weighted tested flux. No orientation factor
is suppressed: the real Jacobian is the squared complex determinant. -/
theorem testedFlux_change_integral (s : Set (Vec (d+1))) (hs : MeasurableSet s)
    (φ : Vec (d+1) → Vec (d+1)) (inj : InjOn φ s)
    (dφ : ∀ x ∈ s, DifferentiableAt ℂ φ x)
    (P : Matrix (Fin (d+1)) (Fin n) ℂ) (g : Fin n → Vec (d+1) → ℂ)
    (dg : ∀ x ∈ s, ∀ i, DifferentiableAt ℂ (g i) (φ x)) (ψ w : Vec (d+1) → ℂ)
    (dψ : ∀ x ∈ s, DifferentiableAt ℝ ψ (φ x)) :
    ∫ y in φ '' s, w y * testedFlux ψ P g y ∂μ =
      ∫ x in s, w (φ x) * testedFlux (ψ ∘ φ) P (fun i => g i ∘ φ) x ∂μ := by
  have hd (x) (hx : x ∈ s) := ((dφ x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt (s:=s)
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs hd inj]
  apply setIntegral_congr_fun hs; intro x hx
  dsimp only
  rw [normSq_real_det (fderiv ℂ φ x),testedFlux_change _ _ _ _ x (dψ x hx) (dg x hx) (dφ x hx)]
  rw [Complex.real_smul]; ring

/-- The corresponding positive logarithmic volume mass is likewise a genuine
globally integrable-density candidate, not a coordinate-dependent symbol. -/
theorem logMass_change_integral (s : Set (Vec (d+1))) (hs : MeasurableSet s)
    (φ : Vec (d+1) → Vec (d+1)) (inj : InjOn φ s)
    (dφ : ∀ x ∈ s, DifferentiableAt ℂ φ x)
    (P : Matrix (Fin (d+1)) (Fin n) ℂ) (g : Fin n → Vec (d+1) → ℂ)
    (dg : ∀ x ∈ s, ∀ i, DifferentiableAt ℂ (g i) (φ x)) (w : Vec (d+1) → ℝ) :
    ∫ y in φ '' s, w y * ‖invariantForm P g y axis‖^2 ∂μ =
      ∫ x in s, w (φ x) * ‖invariantForm P (fun i => g i ∘ φ) x axis‖^2 ∂μ := by
  have hd (x) (hx : x ∈ s) := ((dφ x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt (s:=s)
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs hd inj]
  apply setIntegral_congr_fun hs; intro x hx
  dsimp only
  rw [normSq_real_det (fderiv ℂ φ x),invariantForm_pullback P g φ x axis (dg x hx) (dφ x hx),top_form_change,norm_mul]
  rw [smul_eq_mul]; ring

end EAC.ResultI.StrictCone
end
