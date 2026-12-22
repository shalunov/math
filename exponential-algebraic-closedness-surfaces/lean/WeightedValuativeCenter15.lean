module
public import WeightedBranchCenter15
public import Mathlib.RingTheory.HahnSeries.Valuation
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
variable {K L:Type} [Field K] [Field L] [Algebra K L] {R:Type} [CommRing R] [IsDomain R] [Algebra K R]

theorem regular_mul_const (x y:HahnSeries ℤ L) (hx:0≤x.orderTop) (hy:0≤y.orderTop) :
    (x*y).coeff 0=x.coeff 0*y.coeff 0 := by
  rcases hx.eq_or_lt with h|h
  · rcases hy.eq_or_lt with k|k
    · have hxy : (x*y).orderTop=0 := by rw [orderTop_mul,←h,←k,zero_add]
      have c {s:HahnSeries ℤ L} (e:s.orderTop=0) : s.leadingCoeff=s.coeff 0 := by rw [leadingCoeff,e];rfl
      rw [←c hxy,leadingCoeff_mul,c h.symm,c k.symm]
    · have xy : (0:WithTop ℤ)<(x*y).orderTop := by rw [orderTop_mul,←h,zero_add];exact k
      rw [coeff_eq_zero_of_lt_orderTop xy,coeff_eq_zero_of_lt_orderTop k,mul_zero]
  · have xy : (0:WithTop ℤ)<(x*y).orderTop := by
      rw [orderTop_mul];exact lt_of_lt_of_le h (le_add_of_nonneg_right hy)
    rw [coeff_eq_zero_of_lt_orderTop xy,coeff_eq_zero_of_lt_orderTop h,zero_mul]

set_option backward.isDefEq.respectTransparency false in
def branchResidue (φ:R→ₐ[K]HahnSeries ℤ L) (reg:∀x,0≤(φ x).orderTop) : R→ₐ[K]L where
  toFun x := (φ x).coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := (congrArg (fun h:HahnSeries ℤ L=>h.coeff 0) (map_mul φ x y)).trans (regular_mul_const _ _ (reg x) (reg y))
  commutes' c := by
    rw [φ.commutes]
    rw [HahnSeries.algebraMap_apply']
    rw [PowerSeries.algebraMap_apply]
    rw [HahnSeries.ofPowerSeries_C,HahnSeries.C_apply,HahnSeries.coeff_single_same]

theorem actual_branch_center {d:ℕ} (φ:R→ₐ[K]HahnSeries ℤ L) (reg:∀x,0≤(φ x).orderTop)
    (t:R) (order:(φ t).orderTop=1) (z:Fin d→R)
    (ind:AlgebraicIndependent K (fun i=>(φ (z i)).coeff 0))
    (bound:∀m (v:Fin m→R),AlgebraicIndependent K v→m≤d+1) :
    let P:=RingHom.ker (branchResidue φ reg).toRingHom
    P∈(Ideal.span {t}).minimalPrimes ∧ P.height=1 := by
  apply actual_center (branchResidue φ reg) t _ _ z ind bound
  · rintro rfl
    simp at order
  · change (φ t).coeff 0=0
    apply coeff_eq_zero_of_lt_orderTop
    rw [order]
    norm_num

end EAC.ResultI.Weighted15
end
