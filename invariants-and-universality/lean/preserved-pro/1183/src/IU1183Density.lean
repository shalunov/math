module
public import IU1183WeakStar
@[expose] public section
open MeasureTheory Set Function
open scoped Cardinal symmDiff
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
attribute [local instance] stoneBorel stoneBorelSpace

universe u

/-- The completed fair-coin measure algebra has density character exactly
the cardinality of the independent coordinate family. -/
theorem stone_density {I Ω : Type u} [Infinite I] {A : ConcreteSetAlgebra Ω}
    (m : FinitePositiveEventCharge A) [IsProbabilityMeasure (stoneLaw m)]
    (hA : #A.Event ≤ #I) (c : I → A.Event)
    (hc : ∀ i j, i ≠ j → (m.value (evDelta (c i) (c j))).toReal = (1/2 : ℝ)) :
    IsLeast {κ : Cardinal.{u} | ∃ D : Set (EventMeasureAlgebra (stoneLaw m)), Dense D ∧ #D = κ}
      (#I) := by
  classical
  let f (i : I) := stoneBase m (c i)
  have sep (i j : I) (h : i ≠ j) : dist (f i) (f j) = (1/2 : ℝ) := by
    have he := hc i j h
    rw [stoneBase_mass, (stoneBase_boolean m).delta] at he
    rw [ProbabilityAlgebra.dist_eq]
    exact he
  have lower (D : Set (EventMeasureAlgebra (stoneLaw m))) (hD : Dense D) : #I ≤ #D := by
    have hnear (i : I) := Metric.mem_closure_iff.mp (hD (f i)) (1/4 : ℝ) (by norm_num)
    choose x hx hdist using hnear
    apply Cardinal.mk_le_of_injective (f := fun i => (⟨x i,hx i⟩ : D))
    intro i j hij
    have he : x i = x j := congrArg Subtype.val hij
    by_contra hne
    have h := dist_triangle (f i) (x i) (f j)
    rw [sep i j hne,dist_comm (x i) (f j)] at h
    have hj := hdist j
    rw [← he] at hj
    linarith [hdist i]
  refine ⟨⟨range (stoneBase m),stoneBase_dense m,?_⟩,?_⟩
  · exact le_antisymm (Cardinal.mk_range_le.trans hA) (lower _ (stoneBase_dense m))
  · rintro κ ⟨D,hD,rfl⟩
    exact lower D hD

#print axioms stone_density
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
