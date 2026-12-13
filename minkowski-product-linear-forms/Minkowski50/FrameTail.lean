module

public import Minkowski50.FrameInt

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

lemma bmat_tail {M : Submodule ℝ (J → ℝ)} (B : Module.Basis.SmithNormalForm (coeff M) J r)
    (e : K → J) (he : Function.Injective e) (hne : ∀ i, e i ∉ Set.range B.f)
    (z : K → ℤ) (hz : (bmat B.bM).submatrix id e *ᵥ liftZ z ∈ M) : z = 0 := by
  let y := ∑ i, z i • B.bM (e i)
  have hy : y ∈ coeff M := by
    rw [coeff_mem]
    have heq : liftZ y = (bmat B.bM).submatrix id e *ᵥ liftZ z := by
      ext j
      simp [liftZ,y,Matrix.mulVec,dotProduct,bmat,Finset.sum_apply,mul_comm]
    exact heq.symm ▸ hz
  ext i
  have hh : B.bM.coord (e i) y = 0 :=
    B.repr_eq_zero_of_notMem_range ⟨y,hy⟩ (hne i)
  change z i = 0
  rw [show y = ∑ j, z j • B.bM (e j) from rfl,map_sum,Finset.sum_eq_single i] at hh
  · rw [map_smul] at hh
    simpa [Module.Basis.coord_apply] using hh
  · intro j _ hn
    rw [map_smul]
    simp [Module.Basis.coord_apply,he.ne hn, (he.ne hn).symm]
  · simp

lemma over_of_cols (X : Matrix I J ℝ) (Y : Matrix I K ℝ)
    (h : ∀ j, Y.col j ∈ LinearMap.range X.mulVecLin) : Over X Y := by
  choose f hf using h
  exact ⟨Matrix.of (fun i j => f j i),by ext i j; exact (congrFun (hf j) i).symm⟩

lemma over_mulvec {X : Matrix I J ℝ} {Y : Matrix I K ℝ} (h : Over X Y) (v : K → ℝ) :
    Y *ᵥ v ∈ LinearMap.range X.mulVecLin := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨C *ᵥ v,Matrix.mulVec_mulVec v _ _⟩

end Inhomogeneous.Frame
end
