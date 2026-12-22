module
public import StrictDivisorResidue15
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

def normalOrders (C : Rows n (d+1)) : Vec n := fun i => (C i 0 : ℂ)

theorem normalColumn (P : Matrix (Fin (d+1)) (Fin n) ℂ) (C : Rows n (d+1))
    (u : Fin n → Vec (d+1) → ℂ) (y : Vec d) (i : Fin (d+1)) :
    (P * cornerJac C u (boundaryInclusion d y)) i 0 = (P *ᵥ normalOrders C) i := by
  simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,normalOrders,boundaryJac_normal]

/-- Nonzero residue of a decomposable logarithmic volume is itself a
single decomposable logarithmic volume of lower degree, up to a fixed
nonzero scalar. Both the new row matrix and this scalar are independent
of the analytic units, and of the point on the divisor. -/
theorem residue_is_one_volume (P : Matrix (Fin (d+1)) (Fin n) ℂ) (C : Rows n (d+1))
    (nz : P *ᵥ normalOrders C ≠ 0) :
    ∃ (Q : Matrix (Fin d) (Fin n) ℂ) (c : ℂ), c ≠ 0 ∧
    ∀ (u : Fin n → Vec (d+1) → ℂ) (y : Vec d),
      (∀ i, DifferentiableAt ℂ (u i) (boundaryInclusion d y)) →
      c * (P * cornerJac C u (boundaryInclusion d y)).det =
        (Q * cornerJac (remainingOrders C) (fun i => u i ∘ boundaryInclusion d) y).det := by
  classical
  let e : Vec (d+1) := Pi.single 0 1
  have ne : e ≠ 0 := by intro h; simpa [e] using congrFun h 0
  obtain ⟨g,hg⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R:=ℂ) nz ne
  let T := g.toLinearEquiv.toLinearMap.toMatrix'
  let N := T * P
  let Q := N.submatrix Fin.succ id
  refine ⟨Q,T.det,?_,?_⟩
  · intro h
    obtain ⟨v,nv,hv⟩ := T.exists_mulVec_eq_zero_iff.mpr h
    exact nv (g.injective (by simpa [T] using hv))
  · intro u y diff
    let J := cornerJac C u (boundaryInclusion d y)
    have col (i : Fin (d+1)) : (N * J) i 0 = e i := by
      rw [show (N * J) i 0 = (N *ᵥ normalOrders C) i from normalColumn N C u y i]
      simp only [N,← Matrix.mulVec_mulVec,T,LinearMap.toMatrix'_mulVec]
      exact congrFun hg i
    have eq : (N*J).det = ((N*J).submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
      · simp [col,e]
      · intro i _ ni; simp [col,e,ni]
      · simp
    have sub : (N * J).submatrix Fin.succ Fin.succ =
      Q * cornerJac (remainingOrders C) (fun i => u i ∘ boundaryInclusion d) y := by
      ext a b; simp [Q,J,Matrix.mul_apply,Matrix.submatrix_apply,boundaryJac_tangent C u y diff]
    exact (show T.det * (P*J).det = (N*J).det by change T.det * (P*J).det = ((T*P)*J).det; rw [Matrix.mul_assoc,Matrix.det_mul]).trans
      (eq.trans (congrArg Matrix.det sub))

end EAC.ResultI.StrictCone
end
