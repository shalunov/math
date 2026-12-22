module
public import StrictHolomorphicResidueBound15
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
namespace EAC.ResultI.StrictCone
variable {d : ℕ}

/-- The true real logarithmic primitive. The formula is valid across the
branch cut of the principal log because the local ratio is normalized to
one at the base point. -/
theorem realLogPrimitive (g : Vec d → ℂ) (x : Vec d) (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    HasFDerivAt (fun y => Real.log ‖g y‖)
      (Complex.reCLM.comp (((g x)⁻¹ • fderiv ℂ g x).restrictScalars ℝ)) x := by
  let h := fun y => (g x)⁻¹ • g y
  have hx : h x = 1 := by simp [h,nz]
  have dh : HasFDerivAt h ((g x)⁻¹ • fderiv ℂ g x) x := by
    simpa only [h,Pi.smul_def] using hg.hasFDerivAt.const_smul ((g x)⁻¹)
  have dl := dh.clog (hx ▸ Complex.one_mem_slitPlane)
  rw [hx,inv_one,one_smul] at dl
  have dr := Complex.reCLM.hasFDerivAt.comp x (dl.restrictScalars ℝ)
  apply (dr.add_const (Real.log ‖g x‖)).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.tendsto.eventually_ne nz] with y hy
  change _ = (Complex.log ((g x)⁻¹ * g y)).re + _
  rw [Complex.log_re,norm_mul,norm_inv,Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr nz))
    (norm_ne_zero_iff.mpr hy), Real.log_inv]
  ring

/-- The (1,0)-part of d log |g|² is dg/g, in every complex direction,
with the normalization in which partial h(v)=(d h(v)-i d h(iv))/2. -/
theorem wirtinger_log_abs_sq (g : Vec d → ℂ) (x v : Vec d) (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    (fderiv ℝ (fun y => Real.log ‖g y‖) x v : ℂ) - Complex.I *
      (fderiv ℝ (fun y => Real.log ‖g y‖) x (Complex.I • v) : ℂ) =
      fderiv ℂ g x v / g x := by
  let L := (g x)⁻¹ • fderiv ℂ g x
  rw [(realLogPrimitive g x hg nz).fderiv]
  change ((L v).re : ℂ) - Complex.I * ((L (Complex.I • v)).re : ℂ) = _
  rw [map_smul]
  change ((L v).re : ℂ) - Complex.I * ((Complex.I * L v).re : ℂ) = _
  have id (z : ℂ) : (z.re : ℂ) - Complex.I * ((Complex.I * z).re : ℂ) = z := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [id]
  simp [L,div_eq_inv_mul]

end EAC.ResultI.StrictCone
end
