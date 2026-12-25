module
public import IU1183HilbertDensity
@[expose] public section
open Set
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183

universe u

/-- The product with the Hilbert model of matching infinite density
stays within the same density bound. -/
theorem model_product_density (Y : Type u) [TopologicalSpace Y] (h : ℵ₀ ≤ metricDensity Y) :
    metricDensity (Y × ℓ²((metricDensity Y).ord.ToType, ℝ)) ≤ metricDensity Y := by
  let I := (metricDensity Y).ord.ToType
  have hi : #I = metricDensity Y := Cardinal.mk_ord_toType _
  have : Infinite I := Cardinal.aleph0_le_mk_iff.mp (h.trans_eq hi.symm)
  obtain ⟨A,hA,ha⟩ := (metricDensity_isLeast Y).1
  obtain ⟨B,hB,hb⟩ := (metricDensity_isLeast ℓ²(I, ℝ)).1
  refine ((metricDensity_isLeast _).2 ⟨_,hA.prod hB,rfl⟩).trans ?_
  rw [Cardinal.mk_congr (Equiv.Set.prod A B), Cardinal.mk_prod,
    Cardinal.lift_id, Cardinal.lift_id, ha, hb, l2_density, hi, Cardinal.mul_eq_self h]

#print axioms model_product_density
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
