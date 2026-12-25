module
public import IU1183Identification
public import IU1183ShiftReindex
public import IU1183HilbertDensity
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000


/-- A real Hilbert model of the specified infinite Hilbert dimension.
Record the topological density separately from the orthonormal basis. -/
def HilbertModel (Y : Type u) [TopologicalSpace Y] (κ : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ κ ∧ metricDensity Y = κ ∧ Infinite κ.ord.ToType ∧ #κ.ord.ToType = κ ∧
    Nonempty (HilbertBasis κ.ord.ToType ℝ ℓ²(κ.ord.ToType,ℝ)) ∧
    Nonempty (Y ≃ₜ ℓ²(κ.ord.ToType,ℝ))

variable {Y : Type u} [TopologicalSpace Y] {κ : Cardinal.{u}}

theorem ControlledCollapse.model (h : ControlledCollapse.{w} Y) (hd : metricDensity Y = κ) :
    HilbertModel Y κ := by
  subst κ
  have ha := h.1.2.2.2.1
  exact ⟨ha,rfl,Cardinal.infinite_iff.mpr (ha.trans_eq (Cardinal.mk_ord_toType _).symm),
    Cardinal.mk_ord_toType _,⟨HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)⟩,h.identification⟩

/-- Change the model to a prescribed Hilbert space with that basis size. -/
theorem HilbertModel.of_basis (h : HilbertModel Y κ) {I : Type u} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis I ℝ H) (hi : #I = κ) :
    Nonempty (Y ≃ₜ H) := by
  obtain ⟨_,_,_,hc,_,⟨e⟩⟩ := h
  obtain ⟨a⟩ := Cardinal.eq.mp (hc.trans hi.symm)
  exact ⟨(e.trans (l2_reindex a)).trans b.repr.symm.toHomeomorph⟩

theorem HilbertModel.dimension (h : HilbertModel Y κ) {I : Type u} [Infinite I] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis I ℝ H) (e : Y ≃ₜ H) :
    #I = κ := by
  apply Cardinal.lift_inj.{u,v}.mp
  rw [← hilbertBasis_density b, ← metricDensity_homeomorph e, h.2.1]

#check HilbertModel
#print axioms ControlledCollapse.model
#print axioms HilbertModel.of_basis
#print axioms HilbertModel.dimension
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

