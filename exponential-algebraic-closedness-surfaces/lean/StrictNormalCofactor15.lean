module
public import StrictWeakMass15
public import StrictCrossingBound15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory
namespace EAC.ResultI.StrictCone
variable {d n r : ℕ}

def chartMonomial (C : Rows n d) (u : Fin n → Vec d → ℂ) (i : Fin n) (x : Vec d) : ℂ :=
  u i x * monMap C x i

def axis (j : Fin d) : Vec d := Pi.single j 1

theorem chartMonomial_analytic (C : Rows n d) (u : Fin n → Vec d → ℂ) (x : Vec d) (hx : Torus x)
    (an : ∀ i, AnalyticAt ℂ (u i) x) (i) : AnalyticAt ℂ (chartMonomial C u i) x := by
  apply (an i).fun_mul
  change AnalyticAt ℂ (fun y : Vec d => ∏ j, (y j)^(C i j)) x
  apply Finset.analyticAt_fun_prod
  intro j _
  exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin d => ℂ) j).analyticAt _).fun_zpow (hx j)

theorem t_axis (t : Vec d) (j : Fin d) : t j • axis j = t * axis j := by
  ext k; by_cases e : k=j
  · subst k; simp [axis]
  · simp [axis,e]

/-- Every cofactor of the actual invariant form has only simple poles in
its own coordinate directions: the omitted normal is absent from the
denominator. The numerator is a minor of the true normalized Jacobian. -/
theorem normalized_coefficient (P : Matrix (Fin r) (Fin n) ℂ) (C : Rows n d)
    (u : Fin n → Vec d → ℂ) (σ : Fin r → Fin d) (t : Vec d) (ht : Torus t)
    (an : ∀ i, AnalyticAt ℂ (u i) t) (nz : ∀ i, u i t ≠ 0) :
    (∏ a, t (σ a)) * invariantForm P (chartMonomial C u) t (fun a => axis (σ a)) =
      ((P * cornerJac C u t).submatrix id σ).det := by
  let ω := invariantForm P (chartMonomial C u) t
  have eq := ω.map_smul_univ (fun a => t (σ a)) (fun a => axis (σ a))
  change ω _ = (∏ a, t (σ a)) * ω _ at eq
  rw [←eq]
  rw [invariantForm_apply,← Matrix.det_transpose ((P * cornerJac C u t).submatrix id σ)]
  apply congrArg Matrix.det; ext a b
  change (∑ i, P b i * (fderiv ℂ (chartMonomial C u i) t (t (σ a) • axis (σ a)) / _)) =
    (P * cornerJac C u t) b (σ a)
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have h := (chartMonomial_analytic C u t ht an i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_toricLine t (axis (σ a))) (toricLine_zero _ _).symm
  rw [t_axis,← h.deriv]
  exact (cornerJac_actual C u t ht nz (fun k => (an k).differentiableAt) i (σ a)).symm

theorem normalized_coefficient_continuous (P : Matrix (Fin r) (Fin n) ℂ) (C : Rows n d)
    (u : Fin n → Vec d → ℂ) (σ : Fin r → Fin d)
    (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0) :
    ContinuousAt (fun t => ((P * cornerJac C u t).submatrix id σ).det) 0 := by
  have c : Continuous (fun m : Matrix (Fin n) (Fin d) ℂ => ((P * m).submatrix id σ).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun m : Matrix (Fin n) (Fin d) ℂ => (P * m) i (σ j))
    exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_const.matrix_mul continuous_id))
  exact c.continuousAt.comp (cornerJac_continuousAt C u an nz)

end EAC.ResultI.StrictCone
end
