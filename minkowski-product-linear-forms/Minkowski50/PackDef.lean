module

public import Minkowski50.FrameAdapt

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

structure Pack (n : ℕ) where
  k : ℕ
  X : Matrix (Fin n) (Fin k) ℝ
  z : Z X
  full : Full X

lemma Pack.le (p : Pack n) : p.k ≤ n := by simpa using p.full.size

def gram (A : Mat n) (p : Pack n) := vol (A*p.X)

lemma gram_pos {A : Mat n} (ha : A.det ≠ 0) (p : Pack n) : 0 < gram A p :=
  (full_pos _).mp (((full_sq _).mpr ha).mul p.full)

lemma convert_frame (A : Mat n) (U : Matrix (Fin n) J ℝ) (h : Z U) (hu : Full U) :
    ∃ p : Pack n, p.k = Fintype.card J ∧ gram A p = vol (A*U) := by
  let e := (Fintype.equivFin J).symm
  have hf : Full (U.submatrix id e) := by
    rw [full_pos,vol_reorder]; exact (full_pos _).mp hu
  refine ⟨⟨Fintype.card J,U.submatrix id e,h.cut id e,hf⟩,rfl,?_⟩
  change vol (A*U.submatrix id e) = _
  rw [show A*(U.submatrix id e) = (A*U).submatrix id e by
    rw [Matrix.submatrix_mul A U id id e Function.bijective_id,Matrix.submatrix_id_id],
    vol_reorder]

lemma Full.head {X : Matrix I J ℝ} {Y : Matrix I K ℝ} (h : Full (X.fromCols Y)) : Full X := by
  intro u v he
  have hh : Sum.elim u (0:K → ℝ) = Sum.elim v (0:K → ℝ) := h (by
    rw [Matrix.fromCols_mulVec_sumElim,Matrix.fromCols_mulVec_sumElim,he])
  exact funext (fun i => congrFun hh (Sum.inl i))

lemma rebasis_eq (X : Matrix I J ℝ) (B : Module.Basis J ℤ (J → ℤ)) (T : Finset J) :
    vol (Matrix.fromCols (X*first T (bmat B)) (X*last T (bmat B))) = vol X := by
  rw [← Matrix.mul_fromCols,partition_cols,
    show X*((bmat B).submatrix id (Equiv.sumCompl (fun j => j ∈ T))) =
      (X*bmat B).submatrix id (Equiv.sumCompl (fun j => j ∈ T)) by
        rw [Matrix.submatrix_mul X (bmat B) id id _ Function.bijective_id,Matrix.submatrix_id_id],
    vol_reorder,vol_right,bmat_unit,mul_one]

end Inhomogeneous.Frame
end
