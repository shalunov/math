module

public import Minkowski50.FrameLinear
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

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

def liftZ (z : I → ℤ) : I → ℝ := fun i => z i

def linearLift (I : Type*) : (I → ℤ) →ₗ[ℤ] (I → ℝ) where
  toFun := liftZ
  map_add' := by intros; ext; simp [liftZ]
  map_smul' := by intros; ext; simp [liftZ]

lemma liftZ_inj : Function.Injective (liftZ (I:=I)) := by
  intro x y h
  ext i
  exact Int.cast_injective (α:=ℝ) (congrFun h i)

@[simp] lemma liftZ_zero : liftZ (0 : I → ℤ) = 0 := by ext; simp [liftZ]

lemma Z.trans {X : Matrix I J ℝ} (h : Z X) : Z Xᵀ := fun i j => h j i

lemma integral_null {X : Matrix I J ℝ} (h : Z X) (hn : ¬ Full X) :
    ∃ z : J → ℤ, z ≠ 0 ∧ X *ᵥ liftZ z = 0 := by
  have hz : (Xᵀ*X).det = 0 := by
    exact le_antisymm (not_lt.mp (mt (full_pos X).mpr hn)) (vol_nn X)
  choose g hg using h.trans.mul h
  let G : Matrix J J ℤ := Matrix.of g
  have hg' : (G.det : ℝ) = (Xᵀ*X).det := by simp [G,Matrix.det_apply',hg]
  have hd : G.det = 0 := by exact_mod_cast hg'.trans hz
  obtain ⟨z,hz',hgz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hz'' : (Xᵀ*X) *ᵥ liftZ z = 0 := by
    rw [← liftZ_zero,← hgz]
    ext i
    simp [liftZ,Matrix.mulVec,dotProduct,G,hg]
  refine ⟨z,hz',dotProduct_self_eq_zero.mp ?_⟩
  have hh := congrArg (fun v => liftZ z ⬝ᵥ v) hz''
  simpa only [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,
    dotProduct_zero] using hh

def bmat (B : Module.Basis J ℤ (J → ℤ)) : Matrix J J ℝ :=
  Matrix.of fun i j => (B j i : ℝ)

lemma bmat_z (B : Module.Basis J ℤ (J → ℤ)) : Z (bmat B) := fun i j => ⟨B j i,rfl⟩

lemma bmat_unit (B : Module.Basis J ℤ (J → ℤ)) : (bmat B).det^2 = 1 := by
  let e := Pi.basisFun ℤ J
  let M := e.toMatrix B
  let N := B.toMatrix e
  have he : M * N = 1 := (e.toMatrix_mul_toMatrix B e).trans e.toMatrix_self
  have hu : IsUnit M.det := isUnit_iff_exists_inv.mpr ⟨N.det, ((Matrix.det_mul _ _).symm.trans
    ((congrArg Matrix.det he).trans Matrix.det_one))⟩
  have hd : (bmat B).det = (M.det : ℝ) := by
    simp [bmat,M,e,Matrix.det_apply',Module.Basis.toMatrix_apply,Pi.basisFun_repr]
  rcases Int.isUnit_iff.mp hu with h|h <;> rw [hd,h] <;> norm_num

lemma vol_reorder (X : Matrix I J ℝ) (e : K ≃ J) :
    vol (X.submatrix id e) = vol X := by
  unfold vol
  rw [Matrix.transpose_submatrix, ←Matrix.submatrix_mul Xᵀ X e id e Function.bijective_id,
    Matrix.det_submatrix_equiv_self]

lemma Z.cut {X : Matrix I J ℝ} (hx : Z X) (f : K → I) (g : L → J) : Z (X.submatrix f g) :=
  fun i j => hx (f i) (g j)

lemma Z.join {X : Matrix I J ℝ} {Y : Matrix I K ℝ} (h : Z X) (g : Z Y) : Z (X.fromCols Y) := by
  intro i j
  cases j with
  | inl j => exact h i j
  | inr j => exact g i j

def coeff (M : Submodule ℝ (I → ℝ)) : Submodule ℤ (I → ℤ) :=
    (M.restrictScalars ℤ).comap (linearLift I)

lemma coeff_mem {M : Submodule ℝ (I → ℝ)} {v : I → ℤ} :
    v ∈ coeff M ↔ liftZ v ∈ M := Iff.rfl

lemma bmat_head {M : Submodule ℝ (J → ℝ)} (B : Module.Basis.SmithNormalForm (coeff M) J r)
    {i : J} (hi : i ∈ Set.range B.f) : (bmat B.bM).col i ∈ M := by
  obtain ⟨u,rfl⟩ := hi
  have ha : B.a u ≠ 0 := by
    intro hz
    exact B.bN.ne_zero u (Subtype.ext (by rw [B.snf,hz,zero_smul];rfl))
  have h : liftZ (B.bN u).val ∈ M := coeff_mem.mp (B.bN u).property
  have he : liftZ (B.bN u).val = (B.a u : ℝ) • (bmat B.bM).col (B.f u) := by
    rw [B.snf]
    ext j
    simp [liftZ,bmat]
  rw [he] at h
  simpa [smul_smul,ha] using M.smul_mem (B.a u : ℝ)⁻¹ h

end Inhomogeneous.Frame
end
