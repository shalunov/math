module
public import IU1183Product

@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open MarkedMatching RelativeFairOrdinals
open scoped SignedVariation
set_option maxHeartbeats 650000
universe u
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {b : X → Cardinal.{u}}

/-- Only positive-mass strata with at least two labels remain. -/
abbrev Varying (μ : Measure X) (b : X → Cardinal.{u}) := {i : Active μ b // 2 ≤ i.1}

abbrev ReducedProduct (μ : Measure X) (b : X → Cardinal.{u}) :=
  (i : Varying μ b) → MapSpace (μ.restrict {x | b x = i.1.1}) i.1.1.ord.ToType

theorem varying_empty_iff (μ : Measure X) (cb : (range b).Countable) :
    IsEmpty (Varying μ b) ↔ μ {x | 2 ≤ b x} = 0 := by
  constructor
  · intro h
    let : Countable (range b) := cb.to_subtype
    let C (i : range b) := {x | 2 ≤ b x} ∩ {x | b x = i.1}
    have hz (i : range b) : μ (C i) = 0 := by
      by_cases hi : 2 ≤ i.1
      · have ht : μ {x | b x = i.1} = 0 := by
          by_contra hn
          exact h.false ⟨⟨i.1,hn,lt_of_lt_of_le (by norm_num) hi⟩,hi⟩
        exact measure_mono_null inter_subset_right ht
      · have he : C i = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          exact hi (le_trans hx.1 (le_of_eq hx.2))
        rw [he,measure_empty]
    exact measure_mono_null (show {x | 2 ≤ b x} ⊆ ⋃ i, C i from
      fun x hx => mem_iUnion.mpr ⟨⟨b x,mem_range_self x⟩,hx,rfl⟩)
      (measure_iUnion_null hz)
  · intro h
    exact ⟨fun i => i.1.2.1 (measure_mono_null
      (fun x hx => le_trans i.2 (le_of_eq (Eq.symm hx))) h)⟩

theorem discarded_subsingleton (i : Active μ b) (h : ¬ 2 ≤ i.1) :
    Subsingleton (MapSpace (μ.restrict {x | b x = i.1}) i.1.ord.ToType) := by
  constructor
  intro f g
  obtain ⟨a,rfl⟩ := mkLabel_surj _ _ f
  obtain ⟨c,rfl⟩ := mkLabel_surj _ _ g
  apply Quotient.sound
  change a.val =ᵐ[μ.restrict {x | b x = i.1}] c.val
  apply Eventually.of_forall
  intro x
  by_contra hn
  apply h
  have t : 2 ≤ #i.1.ord.ToType := Cardinal.two_le_iff.mpr ⟨a.val x,c.val x,hn⟩
  rwa [Cardinal.mk_ord_toType] at t

variable [IsFiniteMeasure μ]

/-- Projection discards the trivial strata. Its inverse fills precisely those
coordinates by their unique values. Both maps are continuous coordinatewise. -/
def reduceProduct (z : LabelProduct μ b) : LabelProduct μ b ≃ₜ ReducedProduct μ b := by
  classical
  let project (f : LabelProduct μ b) : ReducedProduct μ b := fun i => f i.1
  let fill (g : ReducedProduct μ b) : LabelProduct μ b :=
    fun i => if h : 2 ≤ i.1 then g ⟨i,h⟩ else z i
  refine ⟨⟨project,fill,?_,?_⟩,?_,?_⟩
  · intro f
    funext i
    by_cases h : 2 ≤ i.1
    · simp only [fill,dite_eq_left h,project]
    · exact (discarded_subsingleton i h).elim _ _
  · intro g
    funext i
    simp only [project,fill,dite_eq_left i.2]
  · exact continuous_pi fun i => continuous_apply i.1
  · apply continuous_pi
    intro i
    by_cases h : 2 ≤ i.1
    · simp only [fill,dite_eq_left h]
      exact continuous_apply (⟨i,h⟩ : Varying μ b)
    · simp only [fill,dite_eq_right h]
      exact continuous_const

theorem extreme_reduced {S : Type u} {Y : Type*} [MeasurableSpace S]
    {P : Y → Measure S} [∀ i,IsFiniteMeasure (P i)] {p : S → X}
    (hp : Measurable p) (hP : ∀ i, (P i).map p = μ) (hc : GeneratedCompleteLiftFamily P p μ)
    (z : normBoundary P) :
    ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
      Countable (Varying μ b) ∧ Nonempty (ReducedProduct μ b ≃ₜ normBoundary P) ∧
      Nonempty (ReducedProduct μ b ≃ₜ weakBoundary P) ∧
      (IsEmpty (Varying μ b) ↔ μ {x | 2 ≤ b x} = 0) ∧
      ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (weakBoundary P ≃ₜ Unit)) ↔
        μ {x | 2 ≤ b x} = 0) := by
  obtain ⟨b,hb,ha,⟨en⟩,⟨ew⟩,ht⟩ := extreme_product hp hP hc z
  let R := reduceProduct (en.symm z)
  exact ⟨b,hb,inferInstance,⟨R.symm.trans en⟩,⟨R.symm.trans ew⟩,varying_empty_iff μ hb.countable,ht⟩

#print axioms varying_empty_iff
#print axioms reduceProduct
#print axioms extreme_reduced
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
