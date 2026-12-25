module
public import IU1183CollapseInputs
public import Mathlib.Topology.Compactness.SigmaCompact
import all IU1183WeakStar
import all MeasureGeometry
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals ChangingBase1143 EventMeasureAlgebra Representation ProbabilityAlgebra
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1700000
universe w u v

/-- The precise range and measurability conditions of Niemiec 2.1. In
the discrete case the sigma-compact restriction in 3.5 is automatic. -/
theorem label_scope {X J : Type*} [MeasurableSpace X] [TopologicalSpace J] [DiscreteTopology J]
    (f : X → J) :
    (∃ a : LabelFn X J, a.val = f) ↔
      (∀ V : Set J, IsOpen V → MeasurableSet (f ⁻¹' V)) ∧ IsSeparable (range f) := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨fun V _ => ?_,a.countable.isSeparable⟩
    have he : a.val ⁻¹' V = ⋃ j ∈ (range a.val ∩ V), {x | a.val x = j} := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion₂.mpr ⟨_,⟨mem_range_self x,hx⟩,rfl⟩
      · intro hx
        obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp hx
        change a.val x = j at he
        exact show a.val x ∈ V from he.symm ▸ hj.2
    rw [he]
    exact MeasurableSet.biUnion (a.countable.mono inter_subset_left) (fun i _ => a.fiber i)
  · rintro ⟨hm,D,hD,hd⟩
    rw [(isClosed_discrete D).closure_eq] at hd
    exact ⟨⟨f,hD.mono hd,fun j => hm {j} (isOpen_discrete _)⟩,rfl⟩

theorem LabelFn.sigmaCompact_range {X J : Type*} [MeasurableSpace X] [TopologicalSpace J]
    (a : LabelFn X J) : IsSigmaCompact (range a.val) := by
  have : Countable (range a.val) := a.countable.to_subtype
  have eq : range a.val = ⋃ j : range a.val, ({j.val} : Set J) := by
    ext j
    exact ⟨fun hj => mem_iUnion.mpr ⟨⟨j,hj⟩,rfl⟩,fun h => by
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact (show j = k.val from hk).symm ▸ k.property⟩
  exact eq.symm ▸ isSigmaCompact_iUnion_of_isCompact (fun j : range a.val => ({j.val} : Set J))
    (fun _ => isCompact_singleton)

variable {Y : Type u} [TopologicalSpace Y]

/-- The limitation-topology formulation for the full weight bound in
corrected Proposition 2.1, including finite source spaces. -/
theorem RecognitionData.cover_embeddings (h : RecognitionData.{w} Y)
    (D : Type w) [TopologicalSpace D] [IsCompletelyMetrizableSpace D]
    (B : Set (Set D)) (hb : IsTopologicalBasis B)
    (hw : Cardinal.lift.{u} #B ≤ Cardinal.lift.{w} (metricDensity Y))
    (f : D → Y) (hf : Continuous f) (U : Set (Set Y)) (ho : ∀ V ∈ U, IsOpen V)
    (hc : ⋃₀ U = univ) :
    ∃ g : D → Y, IsClosedEmbedding g ∧ StrongZ (range g) ∧
      ∀ x, ∃ V ∈ U, f x ∈ V ∧ g x ∈ V := by
  let R := {p : Y × Y | ∃ V ∈ U, p.1 ∈ V ∧ p.2 ∈ V}
  have hr (y : Y) : R ∈ 𝓝 (y,y) := by
    obtain ⟨V,hV,hy⟩ := mem_sUnion.mp (show y ∈ ⋃₀ U by rw [hc]; exact mem_univ _)
    have hm := (ho V hV).mem_nhds hy
    exact Filter.mem_of_superset (prod_mem_nhds hm hm) (fun p hp => ⟨V,hV,hp⟩)
  obtain ⟨g,hg,close,hz⟩ := h.2.2.2.2.1 D
    ((Cardinal.lift_le.mpr (metricDensity_le_of_basis hb)).trans hw) f hf R hr
  exact ⟨g,hg,hz,close⟩

/-- The same charge which realizes a closed pasting space carries both
boundary topologies and the full finite-mass formula. -/
theorem closed_pasting_recognition {M I : Type*} [CompleteBooleanAlgebra M] [MetricSpace M]
    [ProbabilityAlgebra M] [DenselyOrdered M] (K : Set (I → M)) (hne : K.Nonempty)
    (hc : IsClosed K) (hp : Stable K) :
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m (inclusion K) ∧ BoundaryRecognition.{w} (liftLaw m (inclusion K)) ∧
      ∃ e : K ≃ₜ WeakBoundary m (inclusion K),
        (∀ u t, (e u).values (event K t) = mass (t.eval u.1)) ∧
        ∀ u v, eventTV (e u).law (e v).law = mass (disagreement u.1 v.1) := by
  obtain ⟨m,hm,ha,he⟩ := closed_pasting_realization K hne hc hp
  obtain ⟨ch,br⟩ := charge_recognition.{w} m (inclusion K)
  exact ⟨m,hm,ha,ch,br,he⟩

#check closed_pasting_recognition
#print axioms label_scope
#print axioms LabelFn.sigmaCompact_range
#print axioms RecognitionData.cover_embeddings
#print axioms closed_pasting_recognition
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
