module
public import StrictPositiveFlux15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory
open scoped ComplexConjugate
namespace EAC.ResultI.StrictCone
variable {d n r : ℕ}

theorem analytic_log_norm {g : Vec d → ℂ} {x : Vec d} (an : AnalyticAt ℂ g x)
    (nz : g x ≠ 0) : AnalyticAt ℝ (fun y => Real.log ‖g y‖) x := by
  let b (y : Vec d) := (g x)⁻¹ * g y
  have ab : AnalyticAt ℂ b x := analyticAt_const.mul an
  have hx : b x = 1 := by simp [b,nz]
  have ac := (ab.clog (hx ▸ Complex.one_mem_slitPlane)).restrictScalars (𝕜 := ℝ)
  have hr := (Complex.reCLM.analyticAt _ |>.comp ac).add (analyticAt_const (v:=Real.log ‖g x‖))
  apply hr.congr
  filter_upwards [an.continuousAt.tendsto.eventually_ne nz] with y hy
  symm
  change Real.log ‖g y‖ = (Complex.log ((g x)⁻¹ * g y)).re + _
  rw [Complex.log_re,norm_mul,norm_inv,Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr nz))
    (norm_ne_zero_iff.mpr hy), Real.log_inv]; ring

theorem analytic_log_height (P : Fin n → ℂ) (g : Fin n → Vec d → ℂ) (x : Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) x) (nz : ∀ i, g i x ≠ 0) :
    AnalyticAt ℝ (logHeight P g) x := by
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (analytic_log_norm (an i) (nz i)))

theorem analytic_log_coefficient (P : Matrix (Fin r) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (v : Fin r → Vec d) (x : Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) x) (nz : ∀ i, g i x ≠ 0) :
    AnalyticAt ℂ (fun y => invariantForm P g y v) x := by
  let A (y : Vec d) : Matrix (Fin r) (Fin r) ℂ := fun a b => ∑ i, P b i * (fderiv ℂ (g i) y (v a) / g i y)
  have e : (fun y => invariantForm P g y v) = (fun y => (A y).det) := funext fun y => invariantForm_apply P g y v
  rw [e]
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro j _
  apply Finset.analyticAt_fun_sum
  intro i _
  apply AnalyticAt.fun_mul analyticAt_const
  change AnalyticAt ℂ (fun y => fderiv ℂ (g i) y (v (σ j)) / g i y) x
  exact (((ContinuousLinearMap.apply ℂ ℂ (v (σ j))).analyticAt _).comp (an i).fderiv).fun_div (an i) (nz i)

theorem analytic_cofactor_flux (P : Matrix (Fin (r+1)) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (v : Fin (r+1) → Vec d) (j : Fin (r+1)) (x : Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) x) (nz : ∀ i, g i x ≠ 0) :
    AnalyticAt ℝ (cofactorFlux P g v j) x := by
  have h := (analytic_log_height (P 0) g x an nz).mul
    ((analytic_log_coefficient (fun a i => P a.succ i) g (j.removeNth v) x an nz).restrictScalars (𝕜 := ℝ))
  exact h.mul ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
    ((analytic_log_coefficient P g v x an nz).restrictScalars (𝕜 := ℝ)))

end EAC.ResultI.StrictCone
end
