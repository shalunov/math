module
public import StrictSmoothCutoff15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
namespace EAC.ResultI.StrictCone
variable {d : ℕ}

def cRad (e : ℝ) (z : ℂ) : ℂ := radialCut e z
def wholeCut (e : ℝ) (z : Vec d) : ℂ := ∏ j, cRad e (z j)
theorem cRad_c1 (e : ℝ) : ContDiff ℝ 1 (cRad e) :=
  Complex.ofRealCLM.contDiff.comp (radialCut_c1 e)
theorem wholeCut_c1 (e : ℝ) : ContDiff ℝ 1 (@wholeCut d e) := by
  unfold wholeCut
  apply contDiff_prod
  intro j _
  exact (cRad_c1 e).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => ℂ) j).contDiff

theorem wholeCut_norm_le (e : ℝ) (t : Vec d) : ‖wholeCut e t‖ ≤ 1 := by
  rw [wholeCut,norm_prod]
  apply Finset.prod_le_one₀
  · exact fun _ _ => norm_nonneg _
  · intro i _
    simpa [cRad,abs_of_nonneg (radialCut_bounds e _).1] using (radialCut_bounds e (t i)).2

theorem wholeCut_axis_derivative (e : ℝ) (t : Vec (d+1)) (j : Fin (d+1)) (c : ℂ) :
    fderiv ℝ (wholeCut e) t (c • axis j) =
      fderiv ℝ (cRad e) (t j) c * ∏ a, cRad e (t (j.succAbove a)) := by
  let v := c • axis j
  let L (s : ℝ) := t + s • v
  have dl : HasDerivAt L v 0 := by
    simpa [L] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add t)
  have dl' : HasDerivAt (fun s : ℝ => t j + s • c) c 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const c).const_add (t j))
  have orig := ((wholeCut_c1 e).differentiable (by simp) t).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dl (show t = L 0 by simp [L])
  have first := ((cRad_c1 e).differentiable (by simp) (t j)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dl' (by simp)
  have same : wholeCut e ∘ L =
      (fun s : ℝ => cRad e (t j + s • c) * ∏ a, cRad e (t (j.succAbove a))) := by
    funext s; rw [Function.comp_apply,wholeCut,j.prod_univ_succAbove]
    congr 1
    · simp [L,v,axis]
    · apply Finset.prod_congr rfl; intro a _
      simp [L,v,axis,Fin.succAbove_ne]
  have other := first.mul_const (∏ a, cRad e (t (j.succAbove a)))
  exact (orig.deriv.symm.trans (congrArg (fun f : ℝ → ℂ => deriv f 0) same)).trans other.deriv

theorem wholeCut_wirtinger (e : ℝ) (t : Vec (d+1)) (j : Fin (d+1)) :
    dZ (wholeCut e) t (axis j) =
     ((fderiv ℝ (cRad e) (t j) 1 - Complex.I * fderiv ℝ (cRad e) (t j) Complex.I)/2) *
       ∏ a, cRad e (t (j.succAbove a)) := by
  rw [dZ,← one_smul ℂ (axis j),wholeCut_axis_derivative, one_smul,wholeCut_axis_derivative]
  ring

end EAC.ResultI.StrictCone
end
