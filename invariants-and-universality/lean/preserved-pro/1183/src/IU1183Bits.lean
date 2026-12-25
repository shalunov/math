module
public import IU1183MapSpace
public import IU1183WeakStar

@[expose] public section
open MeasureTheory Set Function
open scoped symmDiff
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
variable {X : Type*} [MeasurableSpace X]

/-- The true fiber identifies two-label maps with the entire event algebra.
The disagreement distance becomes the mass of the symmetric difference. -/
theorem bit_model (μ : Measure X) [IsFiniteMeasure μ] :
    Nonempty (MapSpace μ Bool ≃ᵢ EventMeasureAlgebra μ) := by
  classical
  let e : MapSpace μ Bool → EventMeasureAlgebra μ :=
    Quotient.lift (s := labelSetoid μ Bool)
      (fun f => ofSet μ (f.fiber true)) (by
        intro f g h
        apply (ofSet_eq_iff μ _ _).mpr
        change f.val =ᵐ[μ] g.val at h
        filter_upwards [h] with x hx
        exact congrArg (fun b : Bool => b = true) hx)
  have he (f : LabelFn X Bool) : e (mkLabel μ f) = ofSet μ (f.fiber true) := rfl
  have hi : Isometry e := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    obtain ⟨f,rfl⟩ := mkLabel_surj μ Bool a
    obtain ⟨g,rfl⟩ := mkLabel_surj μ Bool b
    rw [he,he,event_dist_ofSet,dist_mkLabel]
    apply congrArg μ.real
    ext x
    change ((f.val x = true ∧ ¬g.val x = true) ∨ (g.val x = true ∧ ¬f.val x = true)) ↔
      f.val x ≠ g.val x
    cases f.val x <;> cases g.val x <;> decide
  have hs : Surjective e := by
    intro a
    obtain ⟨s,ms,rfl⟩ := event_ofSet_exists a
    let f : LabelFn X Bool := {
      val := fun x => decide (x ∈ s)
      countable := to_countable _
      fiber := by
        intro b
        cases b
        · simp only [decide_eq_false_iff_not]
          exact ms.compl
        · simp only [decide_eq_true_iff]
          exact ms }
    refine ⟨mkLabel μ f, ?_⟩
    rw [he]
    apply (ofSet_eq_iff μ _ _).mpr
    exact Filter.Eventually.of_forall fun x => propext decide_eq_true_iff
  exact ⟨⟨Equiv.ofBijective e ⟨hi.injective,hs⟩,hi⟩⟩

#print axioms bit_model
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
