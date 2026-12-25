import IUHaydonStage
import IUHaydonFace
import IUHaydonSeparated

/-! The terminal law of the Haydon system has uncountable measured type.
The test sets are the zero faces over the actual splitting sets. -/

open Set MeasureTheory
open scoped Cardinal

namespace Haydon

/-- Coherence expresses an earlier event as a pullback from the unsplit
base at every later stage. Its mass there equals its terminal mass by
the prescribed marginals and the successor projection formula. -/
theorem terminal_type (V : Index → Node) {X : Type} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (q : ∀ i, X → (V i).out.X)
    (hm : ∀ i, Measurable (q i)) (hlaw : ∀ i, ν.map (q i) = (V i).out.μ)
    (hc : ∀ i j, i < j → ∀ x, (V j).read i (V i).out ((V j).forget (q j x)) = q i x) :
    ℵ₀ < absoluteMeasuredType ν := by
  let B (i : Index) : Set (V i).out.X := Split.event (V i).F (V i).φ
  let E (i : Index) := q i ⁻¹' B i
  have hB (i : Index) : MeasurableSet (B i) :=
    Split.measurable_event (V i).closed (V i).φ
  have pull (i : Index) {s : Set (V i).out.X} (hs : MeasurableSet s) :
      ν (q i ⁻¹' s) = (V i).out.μ s := by
    rw [← Measure.map_apply (hm i) hs, hlaw i]
  have lower (i : Index) : 3 / 8 ≤ ν (E i) := by
    rw [show E i = q i ⁻¹' B i from rfl, pull i (hB i)]
    exact Split.event_lower (V i).s.μ (V i).closed (V i).cont (V i).large
  have upper (i : Index) : ν (E i) ≤ 1 / 2 := by
    rw [show E i = q i ⁻¹' B i from rfl, pull i (hB i)]
    exact Split.event_upper (V i).s.μ (V i).closed (V i).cont
  refine absoluteMeasuredType_uncountable (A := E) (fun i => hm i (hB i)) lower ?_
  intro i j hij
  let s : Set (V j).s.X := (V j).read i (V i).out ⁻¹' B i
  have hs : MeasurableSet s := ((V j).read i (V i).out).continuous.measurable (hB i)
  have hs' : MeasurableSet ((V j).forget ⁻¹' s) :=
    (V j).forget.continuous.measurable hs
  have old : E i = q j ⁻¹' ((V j).forget ⁻¹' s) := by
    ext x
    change q i x ∈ B i ↔ (V j).read i (V i).out ((V j).forget (q j x)) ∈ B i
    rw [hc i j hij x]
  have small : (V j).s.μ s ≤ 1 / 2 := by
    rw [← (V j).forget_map, Measure.map_apply (V j).forget.continuous.measurable hs,
      ← pull j hs', ← old]
    exact upper i
  rw [old, show E j = q j ⁻¹' B j from rfl, ← preimage_inter, pull j (hs'.inter (hB j))]
  exact Split.event_overlap (V j).s.μ (V j).closed (V j).cont hs small

#print axioms terminal_type

end Haydon
