module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith

public section
open scoped Classical
open Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

/-- Measurable first-cover selection for a fixed finite list of measurable sets.
No uniform choice across input covers or external standard-Borel selector is assumed. -/
theorem exists_selector_of_finite_cover {X I : Type*} [MeasurableSpace X]
    [MeasurableSpace I] [Nonempty I] (U : I → Set X) (hU : ∀ i, MeasurableSet (U i))
    (s : Finset I) : ∃ q : X → I, Measurable q ∧
      ∀ x : X, (∃ i ∈ s, x ∈ U i) → q x ∈ s ∧ x ∈ U (q x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => Classical.choice ‹Nonempty I›, measurable_const,
        fun _ ⟨_, hi, _⟩ => (Finset.notMem_empty _ hi).elim⟩
  | @insert i s hi ih =>
      obtain ⟨q, hq, hq'⟩ := ih
      let Q : X → I := fun x => if x ∈ U i then i else q x
      refine ⟨Q, Measurable.ite (hU i) measurable_const hq, ?_⟩
      intro x hx
      by_cases h : x ∈ U i
      · simp [Q, h]
      · obtain ⟨j, hj, hjx⟩ := hx
        have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left (fun he => h (he ▸ hjx))
        have hgood := hq' x ⟨j, hjs, hjx⟩
        exact ⟨by simpa [Q, h] using Finset.mem_insert_of_mem hgood.1,
          by simpa [Q, h] using hgood.2⟩

/-- Borel quantization of a compact metric space by finitely many actual points,
with uniform strict distance control. -/
theorem exists_borel_quantizer {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset X, ∃ q : X → ↥s, Measurable q ∧ ∀ x, dist x (q x : X) < ε := by
  classical
  obtain ⟨C, _, hC, hcover⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set X)).finite_cover_balls hε
  let s : Finset X := hC.toFinset
  obtain ⟨q, hq, hgood⟩ := exists_selector_of_finite_cover (fun c : X => Metric.ball c ε)
    (fun _ => measurableSet_ball) s
  have hz (x : X) : ∃ c ∈ s, x ∈ Metric.ball c ε := by
    have hx : x ∈ ⋃ y ∈ C, Metric.ball y ε := hcover (mem_univ x)
    obtain ⟨y, hy⟩ := mem_iUnion.mp hx
    obtain ⟨hyC, hy'⟩ := mem_iUnion.mp hy
    exact ⟨y, by simpa [s] using hyC, hy'⟩
  exact ⟨s, fun x => ⟨q x, (hgood x (hz x)).1⟩, hq.subtype_mk,
    fun x => (hgood x (hz x)).2⟩

theorem dist_lt_add_of_same_quantizer {X I : Type*} [PseudoMetricSpace X]
    (a : X → I) (c : I → X) (ε : ℝ) (h : ∀ x, dist x (c (a x)) < ε) {x y : X}
    (he : a x = a y) : dist x y < ε + ε := by
  have hy := h y
  rw [← he, dist_comm] at hy
  exact (dist_triangle x (c (a x)) y).trans_lt (add_lt_add (h x) hy)

variable {X Y I J : Type*}

/-- A cell is marked whenever it meets the actual level, not merely its closure. -/
@[expose] def cellHits (a : X → I) (b : Y → J) (K : Set (X × Y)) (i : I) (j : J) : Prop :=
  ∃ z ∈ K, a z.1 = i ∧ b z.2 = j

@[expose] def cellEnvelope (a : X → I) (b : Y → J) (K : Set (X × Y)) : Set (X × Y) :=
  {z | cellHits a b K (a z.1) (b z.2)}

theorem subset_cellEnvelope (a : X → I) (b : Y → J) (K : Set (X × Y)) :
    K ⊆ cellEnvelope a b K := fun z hz => ⟨z, hz, rfl, rfl⟩

theorem cellEnvelope_mono (a : X → I) (b : Y → J) {K T : Set (X × Y)} (h : K ⊆ T) :
    cellEnvelope a b K ⊆ cellEnvelope a b T := fun _ ⟨z, hz, hx, hy⟩ => ⟨z, h hz, hx, hy⟩

/-- The finite cell envelope of any level sits inside its metric thickening.
The product metric is the max of the two coordinate metrics. -/
theorem cellEnvelope_subset_thickening [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (a : X → I) (b : Y → J) (c : I → X) (d : J → Y) (ε : ℝ)
    (ha : ∀ x, dist x (c (a x)) < ε) (hb : ∀ y, dist y (d (b y)) < ε) (K : Set (X × Y)) :
    cellEnvelope a b K ⊆ Metric.thickening (ε + ε) K := by
  rintro z ⟨u, hu, hx, hy⟩
  have hprod : dist z u < ε + ε := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨dist_lt_add_of_same_quantizer a c ε ha hx.symm,
      dist_lt_add_of_same_quantizer b d ε hb hy.symm⟩
  exact Metric.mem_thickening_iff.mpr ⟨u, hu, hprod⟩

#print axioms exists_borel_quantizer
#print axioms cellEnvelope_subset_thickening

end InvariantsUniversality.Transport.FiniteObservable
