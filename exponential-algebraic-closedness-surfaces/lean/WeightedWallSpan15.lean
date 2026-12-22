module
public import WeightedWallBanks15
public import WeightedRationalPoles15
@[expose] public section
noncomputable section
open Set Matrix Algebra HahnSeries
namespace EAC.ResultI.Weighted15
variable {K L I:Type} [Field K] [Field L] [CharZero L] [CharZero K] [Algebra K L]
  {n:ℕ}

def residueLinear (z:Fin n→L) : (Fin n→ℚ)→ₗ[ℚ]L :=
  ∑i,(LinearMap.proj (R:=ℚ) (φ:=fun _:Fin n=>ℚ) i).smulRight (z i)

theorem residueLinear_apply (z:Fin n→L) (v:Fin n→ℚ) :
    residueLinear z v=∑i,(v i:L)*z i := by
  simp [residueLinear,LinearMap.sum_apply,Rat.smul_def]

theorem residue_span (a:I→Fin n→ℚ) (z:Fin n→L) (r:Fin n→ℚ)
    (mem:r∈Submodule.span ℚ (range a)) :
    residueLinear z r∈Algebra.adjoin K (range (fun i=>residueLinear z (a i))) := by
  let A:=Algebra.adjoin K (range (fun i=>residueLinear z (a i)))
  induction mem using Submodule.span_induction with
  | mem v hv=>obtain ⟨i,rfl⟩:=hv;exact Algebra.subset_adjoin ⟨i,rfl⟩
  | zero=>rw [map_zero];exact A.zero_mem
  | add x y _ _ hx hy=>rw [map_add];exact A.add_mem hx hy
  | smul a x _ hx=>
    rw [map_smul,Rat.smul_def]
    exact A.mul_mem (by simpa using A.algebraMap_mem (a:K)) hx

theorem rowCoeff (z:Fin n→Series L) (v:Row n) (e:ℤ) :
    (rowSeries z v).coeff e=∑i,(v i:L)*(z i).coeff e := by
  rw [rowSeries_apply]
  change (HahnSeries.coeff.addMonoidHom e) (∑ i,v i • z i)=_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _=> (map_zsmul (HahnSeries.coeff.addMonoidHom e) (v i) (z i)).trans (zsmul_eq_mul ..)

theorem adaptedCoeff (z:Fin n→Series L) (U:Rows n n) (r:Row n) (e:ℤ) :
    (rowSeries z (r ᵥ* U)).coeff e = residueLinear (fun j=>(rowSeries z (U j)).coeff e) (fun j=>(r j:ℚ)) := by
  rw [rowCoeff,residueLinear_apply]
  simp only [rowCoeff,vecMul,dotProduct,Int.cast_sum,Int.cast_mul,Rat.cast_intCast,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem unsupported_leading_zero (z:Fin n→Series L) (U:Rows n n) (slow:Set (Fin n))
    (k l:ℕ) (gap:k<l) (h:∀i∈slow, -(k:WithTop ℤ)≤(rowSeries z (U i)).orderTop) :
    ∀i∈slow,(rowSeries z (U i)).coeff (-(l:ℤ))=0 := by
  intro i hi
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  apply lt_of_lt_of_le _ (h i hi)
  exact WithTop.coe_lt_coe.mpr (neg_lt_neg (show (k:ℤ)<(l:ℤ) by exact_mod_cast gap))

end EAC.ResultI.Weighted15
end
