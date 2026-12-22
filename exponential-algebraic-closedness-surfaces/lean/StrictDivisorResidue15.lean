module
public import StrictCornerResidue15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

def boundaryInclusion (d : ℕ) : Vec d →L[ℂ] Vec (d+1) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun j : Fin d => ContinuousLinearMap.proj (R:=ℂ) j))

@[simp] theorem boundaryInclusion_head (y : Vec d) : boundaryInclusion d y 0 = 0 := by
  simp [boundaryInclusion]
@[simp] theorem boundaryInclusion_tail (y : Vec d) (i : Fin d) : boundaryInclusion d y i.succ = y i := by
  simp [boundaryInclusion]

def remainingOrders (C : Rows n (d+1)) : Rows n d := fun i j => C i j.succ

theorem boundaryJac_normal (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ) (y : Vec d) (i : Fin n) :
    cornerJac C u (boundaryInclusion d y) i 0 = (C i 0 : ℂ) := by
  have eq : boundaryInclusion d y * Pi.single 0 1 = 0 := by
    ext j; cases j using Fin.cases with
    | zero => simp
    | succ j => simp [Pi.single_apply]
  simp [cornerJac,eq]

theorem boundaryJac_tangent (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ) (y : Vec d)
    (ha : ∀ i, DifferentiableAt ℂ (u i) (boundaryInclusion d y)) (i : Fin n) (j : Fin d) :
    cornerJac C u (boundaryInclusion d y) i j.succ =
      cornerJac (remainingOrders C) (fun i => u i ∘ boundaryInclusion d) y i j := by
  have eq : boundaryInclusion d (y * Pi.single j 1) =
      boundaryInclusion d y * Pi.single j.succ 1 := by
    ext k; cases k using Fin.cases with
    | zero => simp
    | succ k => simp [Pi.single_apply]
  simp only [cornerJac,remainingOrders,Function.comp_apply]
  rw [((ha i).hasFDerivAt.comp y (boundaryInclusion d).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply,eq]

/-- Residue along an entire boundary component, not only its closed
corner: each minor is the pullback of a log wedge of actual restricted
units and characters; the constants in front are the normal orders. -/
theorem single_divisor_residue (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ) (y : Vec d)
    (diff : ∀ i, DifferentiableAt ℂ (u i) (boundaryInclusion d y)) :
    (P * cornerJac C u (boundaryInclusion d y)).det =
      ∑ r : Fin (d+1), (-1:ℂ)^(r:ℕ) * (∑ i, P r i * (C i 0 : ℂ)) *
        ((P.submatrix r.succAbove id) *
          cornerJac (remainingOrders C) (fun i => u i ∘ boundaryInclusion d) y).det := by
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro r _
  have he : ((P * cornerJac C u (boundaryInclusion d y)).submatrix r.succAbove Fin.succ) =
      P.submatrix r.succAbove id * cornerJac (remainingOrders C) (fun i => u i ∘ boundaryInclusion d) y := by
    ext a b
    simp [Matrix.submatrix_apply,Matrix.mul_apply,boundaryJac_tangent C u y diff]
  rw [he,Matrix.mul_apply]
  simp only [boundaryJac_normal]

end EAC.ResultI.StrictCone
end
