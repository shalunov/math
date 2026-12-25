module
public import IU1183Classification
@[expose] public section
open MeasureTheory Set Function
open scoped Cardinal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra

universe u v

/-- Least cardinality of a dense subset, with no countability restriction. -/
def metricDensity (Y : Type*) [TopologicalSpace Y] : Cardinal :=
  sInf {κ | ∃ D : Set Y, Dense D ∧ #D = κ}

theorem metricDensity_isLeast (Y : Type*) [TopologicalSpace Y] :
    IsLeast {κ | ∃ D : Set Y, Dense D ∧ #D = κ} (metricDensity Y) :=
  ⟨csInf_mem ⟨_,univ,dense_univ,rfl⟩,fun _ h => csInf_le' h⟩

theorem metricDensity_le_of_denseRange {Y : Type u} {Z : Type v}
    [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : Continuous f) (hr : DenseRange f) :
    Cardinal.lift.{u} (metricDensity Z) ≤ Cardinal.lift.{v} (metricDensity Y) := by
  obtain ⟨D,hD,h⟩ := (metricDensity_isLeast Y).1
  rw [← h]
  exact (Cardinal.lift_le.mpr
    ((metricDensity_isLeast Z).2 ⟨_,hr.dense_image hf hD,rfl⟩)).trans Cardinal.mk_image_le_lift

theorem mk_le_metricDensity_of_separated {J : Type u} {Y : Type v} [MetricSpace Y]
    {f : J → Y} {r : ℝ} (hr : 0 < r)
    (h : ∀ i j, i ≠ j → r ≤ dist (f i) (f j)) :
    Cardinal.lift.{v} #J ≤ Cardinal.lift.{u} (metricDensity Y) := by
  classical
  obtain ⟨D,hD,hd⟩ := (metricDensity_isLeast Y).1
  have hnear (i : J) := Metric.mem_closure_iff.mp (hD (f i)) (r / 2) (half_pos hr)
  choose x hx hdist using hnear
  rw [← hd]
  apply Cardinal.lift_mk_le_lift_mk_of_injective (f := fun i => (⟨x i,hx i⟩ : D))
  intro i j hij
  have he : x i = x j := congrArg Subtype.val hij
  by_contra hne
  have ht := (h i j hne).trans (dist_triangle (f i) (x i) (f j))
  rw [dist_comm (x i) (f j),he] at ht
  have hi := hdist i
  rw [he] at hi
  linarith [hdist j]

theorem aleph0_le_eventDensity {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (ha : Splittable μ) (hp : 0 < μ univ) :
    ℵ₀ ≤ metricDensity (EventMeasureAlgebra μ) := by
  obtain ⟨D,hD,hd⟩ := (metricDensity_isLeast (EventMeasureAlgebra μ)).1
  rw [← hd, Cardinal.aleph0_le_mk_set]
  intro hf
  have hdall : D = univ := hf.isClosed.closure_eq.symm.trans hD.closure_eq
  let S := {a : EventMeasureAlgebra μ | 0 < eventMass a}
  have hs : S.Finite := hf.subset (hdall.symm ▸ subset_univ S)
  have hn : S.Nonempty := by
    refine ⟨ofSet μ MeasurableSet.univ,?_⟩
    change 0 < eventMass _
    rw [eventMass_ofSet]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)
  obtain ⟨a,haS,hmin⟩ := Set.exists_min_image S eventMass hs hn
  obtain ⟨s,ms,rfl⟩ := event_ofSet_exists a
  change 0 < eventMass (ofSet μ ms) at haS
  rw [eventMass_ofSet] at haS
  obtain ⟨t,mt,_,ht,hlt⟩ := ha s ms haS
  have htS : ofSet μ mt ∈ S := by
    change 0 < eventMass (ofSet μ mt)
    rwa [eventMass_ofSet]
  have hle := hmin _ htS
  rw [eventMass_ofSet,eventMass_ofSet] at hle
  exact hlt.not_ge hle

#print axioms metricDensity_isLeast
#print axioms metricDensity_le_of_denseRange
#print axioms mk_le_metricDensity_of_separated
#print axioms aleph0_le_eventDensity
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
