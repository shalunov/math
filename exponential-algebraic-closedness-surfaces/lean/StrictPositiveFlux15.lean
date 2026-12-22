module
public import StrictWirtinger15
public import StrictLogCofactor15
public import StrictChartStokes15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory
open scoped ComplexConjugate
namespace EAC.ResultI.StrictCone
variable {d n r : ℕ}
def cofactorFlux (P : Matrix (Fin (r+1)) (Fin n) ℂ) (g : Fin n → Vec d → ℂ)
    (v : Fin (r+1) → Vec d) (j : Fin (r+1)) (x : Vec d) : ℂ :=
  logHeight (P 0) g x * invariantForm (fun a i => P a.succ i) g x (j.removeNth v) *
    conj (invariantForm P g x v)

/-- The actual, positive mass density of a holomorphic logarithmic volume
is the Wirtinger divergence of an explicit flux with single-valued height.
This is a local identity of real derivatives, not a formal exterior symbol. -/
theorem volume_flux_identity (P : Matrix (Fin (r+1)) (Fin n) ℂ) (g : Fin n → Vec d → ℂ)
    (v : Fin (r+1) → Vec d) (x : Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) x) (nz : ∀ i, g i x ≠ 0) :
    ∑ j, (-1 : ℂ)^j.val * dZ (cofactorFlux P g v j) x (v j) =
      (‖invariantForm P g x v‖^2 : ℝ) := by
  let H := logHeight (P 0) g
  let B : Matrix (Fin r) (Fin n) ℂ := fun a i => P a.succ i
  let a (j : Fin (r+1)) (y : Vec d) := invariantForm B g y (j.removeNth v)
  let F (y : Vec d) := invariantForm P g y v
  have da (j) : DifferentiableAt ℂ (a j) x :=
    invariantCoefficient_holomorphic B g x _ an nz
  have dF : DifferentiableAt ℂ F x := invariantCoefficient_holomorphic P g x v an nz
  have dc : DifferentiableAt ℝ (fun y => conj (F y)) x :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x (dF.restrictScalars ℝ)
  obtain ⟨dh,height⟩ := logHeight_deriv (P 0) g x (fun i => (an i).differentiableAt) nz
  change DifferentiableAt ℝ H x at dh
  let w (j : Fin (r+1)) := ∑ i, P 0 i * (fderiv ℂ (g i) x (v j) / g i x)
  have dj (j) : dZ (cofactorFlux P g v j) x (v j) =
      ((∑ i, P 0 i * (fderiv ℂ (g i) x (v j) / g i x)) * a j x +
      H x * fderiv ℂ (a j) x (v j)) * conj (F x) := by
    change dZ (fun y => H y * a j y * conj (F y)) x (v j) = _
    rw [dZ_mul (f:=fun y => H y * a j y) _ (dh.mul ((da j).restrictScalars ℝ)) dc,
      dZ_mul _ dh ((da j).restrictScalars ℝ),dZ_holo _ (da j),dZ_conj_holo _ dF]
    simp [H,height]
  have lap := log_cofactor_expansion P g x v
  have div := log_cofactor_divergence B g x v an nz
  change (∑ j, (-1 : ℂ)^j.val * fderiv ℂ (a j) x (v j)) = 0 at div
  change F x = ∑ j, (-1 : ℂ)^j.val * _ * a j x at lap
  change ∀ j, dZ (cofactorFlux P g v j) x (v j) = (w j * a j x + H x * fderiv ℂ (a j) x (v j)) * conj (F x) at dj
  calc
    _ = (∑ j, (-1 : ℂ)^j.val * w j * a j x) *
        conj (F x) + H x * (∑ j, (-1 : ℂ)^j.val * fderiv ℂ (a j) x (v j)) * conj (F x) := by
      simp_rw [dj]
      simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    _ = F x * conj (F x) := by rw [← lap,div]; ring
    _ = _ := by rw [Complex.mul_conj, ← Complex.sq_norm]

end EAC.ResultI.StrictCone
end
