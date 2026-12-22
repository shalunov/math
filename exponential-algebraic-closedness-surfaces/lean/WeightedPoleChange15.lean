module
public import WeightedAdaptedBasis15
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.HahnSeries.Addition
@[expose] public section
noncomputable section
open Set Module Matrix HahnSeries
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {n : ℕ} {K:Type} [Field K] [CharZero K]

abbrev Series (K:Type) [Zero K] := HahnSeries ℤ K

/-- The Laurent-series expansion of a physical row on the selected branch;
taking a row combination is performed before computing the order. -/
def rowSeries (z : Fin n → Series K) : Row n →ₗ[ℤ] Series K :=
  ∑ i, (LinearMap.proj (R:=ℤ) (φ:=fun _:Fin n=>ℤ) i).smulRight (z i)

theorem rowSeries_apply (z:Fin n→Series K) (r:Row n) : rowSeries z r = ∑i,r i • z i := by
  simp [rowSeries,LinearMap.sum_apply]

def highPart (k:ℤ) (z:Fin n→Series K) : Row n →ₗ[ℤ] ({j:ℤ // j < -k} → K) :=
  LinearMap.pi fun j=> (HahnSeries.coeff.linearMap (R:=ℤ) (V:=K) j.val).comp (rowSeries z)

theorem highPart_zero (k:ℤ) (z:Fin n→Series K) (r:Row n) :
    highPart k z r=0 ↔ (-(k:WithTop ℤ))≤(rowSeries z r).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  constructor
  · intro eq j hj
    exact congrFun eq (⟨j,by exact_mod_cast hj⟩ : {t:ℤ // t < -k})
  · intro all
    exact funext fun j=>all _ (by exact_mod_cast j.2)

def basisRows (B : Basis (Fin n) ℤ (Row n)) : Rows n n := fun i=>B i

theorem row_basis_matrix (B : Basis (Fin n) ℤ (Row n)) :
    ∃ H : Rows n n, (basisRows B)*H=1 ∧ H*(basisRows B)=1 := by
  let S := Pi.basisFun ℤ (Fin n)
  let U := (S.toMatrix B).transpose
  let H := (B.toMatrix S).transpose
  have eq : U = (basisRows B) := by
    ext i j
    exact Pi.basisFun_repr _ _ _ _
  refine ⟨H,eq ▸ ?_,eq ▸ ?_⟩
  · change (S.toMatrix B).transpose * (B.toMatrix S).transpose=1
    rw [← Matrix.transpose_mul,Basis.toMatrix_mul_toMatrix_flip,Matrix.transpose_one]
  · change (B.toMatrix S).transpose * (S.toMatrix B).transpose=1
    rw [← Matrix.transpose_mul,Basis.toMatrix_mul_toMatrix_flip,Matrix.transpose_one]

theorem basis_row_coeff (B:Basis (Fin n) ℤ (Row n)) (v:Row n) (i:Fin n) :
    B.repr (v ᵥ* (basisRows B)) i=v i := by
  have eq : v ᵥ* (basisRows B) = ∑ j,v j • B j := by
    funext t
    simp [basisRows,Matrix.vecMul,dotProduct,Finset.sum_apply]
  rw [eq]
  have same : B.repr (∑ j,v j • B j) = ∑ j,v j • B.repr (B j) := by rw [map_sum]; exact Finset.sum_congr rfl fun j _=>map_smul B.repr (v j) (B j)
  rw [same]
  simp [B.repr_self,Finsupp.smul_apply,Finsupp.single_apply]

/-- An actual paired integral unimodular coordinate change, adapted to the
pole filtration of all rows of the chosen Laurent-series branch over an
arbitrary characteristic-zero residue field. In particular a nonzero fast
part cannot be cancelled by changing any slow row. -/
theorem adapted_pole_change (z:Fin n→Series K) (k:ℤ) :
    ∃ (U H:Rows n n) (slow:Set (Fin n)), U*H=1 ∧ H*U=1 ∧
      ∀v:Row n, (-(k:WithTop ℤ))≤(rowSeries z (v ᵥ* U)).orderTop ↔ ∀ j∉slow,v j=0 := by
  have _ : Module.IsTorsionFree ℤ ({j:ℤ // j < -k} → K) := inferInstance
  obtain ⟨B,slow,h⟩ := integer_adapted_basis (highPart k z)
  obtain ⟨H,id₁,id₂⟩ := row_basis_matrix B
  refine ⟨basisRows B,H,slow,id₁,id₂,fun v=>?_⟩
  rw [←highPart_zero,h]
  simp only [basis_row_coeff]

end EAC.ResultI.Weighted15
end
