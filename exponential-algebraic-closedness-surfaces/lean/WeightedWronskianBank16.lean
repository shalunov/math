module
public import SlabBox14
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

theorem independent_slots {T:Type} [CommRing T] (c:ι→J→T)(v:J→ι→T):
    det (fun i=>∑j,c i j • v j)=
      ∑σ:ι→J,if Function.Injective σ then (∏i,c i (σ i))*det (fun i=>v (σ i)) else 0:=by
  classical
  let D:MultilinearMap T (fun _:ι=>ι→T) T:=detRowAlternating.toMultilinearMap
  change D (fun i=>∑j,c i j • v j)=_
  rw [D.map_sum]
  apply Finset.sum_congr rfl;intro σ h
  rw [D.map_smul_univ];change (∏i,c i (σ i))*det (fun i=>v (σ i))=_
  split_ifs with inj
  · rfl
  · apply mul_eq_zero_of_right
    by_contra hdet
    apply inj
    intro i j eq
    by_contra neq
    exact hdet (det_zero_of_row_eq neq (congrArg v eq))

abbrev L (K:Type) [Field K] (b:ℕ):=AddMonoidAlgebra K (Fin b→ℤ)
def entered (α:J→Fin b→ℤ)(σ:ι→J):Fin b→ℤ:=∑i,α (σ i)
def total (α:J→Fin b→ℤ):Fin b→ℤ:=∑j,α j
def leftOver (α:J→Fin b→ℤ)(σ:ι→J):Fin b→ℤ:=entered α σ-total α
def bankMatrix (α:J→Fin b→ℤ)(c:ι→J→K)(v:J→ι→K):Matrix ι ι (L K b):=
  fun i=>∑j,(single (α j) (c i j):L K b) • (fun r=>algebraMap K (L K b) (v j r))
def shiftedDet (α:J→Fin b→ℤ)(c:ι→J→K)(v:J→ι→K):L K b:=
  single (-total α) 1 * det (bankMatrix α c v)

theorem residual_expansion (α:J→Fin b→ℤ)(c:ι→J→K)(v:J→ι→K):
    shiftedDet α c v=∑σ:ι→J,if Function.Injective σ then
        single (leftOver α σ) ((∏i,c i (σ i))*det (fun i=>v (σ i))) else 0:=by
  classical
  unfold shiftedDet bankMatrix;rw [independent_slots,Finset.mul_sum]
  apply sum_congr rfl;intro σ h;split_ifs with inj
  · have ed:det (fun i r=>algebraMap K (L K b) (v (σ i) r))=algebraMap K (L K b) (det (fun i=>v (σ i))):=(RingHom.map_det (algebraMap K (L K b)) (fun i=>v (σ i))).symm
    rw [ed];change (AddMonoidAlgebra.single (-total α) (1:K):L K b)*((∏i,AddMonoidAlgebra.single (α (σ i)) (c i (σ i)))*AddMonoidAlgebra.single 0 (det (fun i=>v (σ i))))=_
    rw [AddMonoidAlgebra.prod_single,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single]
    simp only [add_zero,one_mul];congr 1;unfold leftOver entered;abel
  · exact mul_zero _
end EAC.ResultI.Weighted15.Wronskian16
end
