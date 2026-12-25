module
public import IU1183VoteContinuity
public import IU1183VoteValid
public import IU1183VoteCut
public import IU1183Extend
public import IU1183ProductProperties
public import IU1183MapDensity
public import IU1183MapNoncompact
public import IU1183MapComplete
public import IU1183MapPower
@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal symmDiff
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
set_option maxHeartbeats 800000
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
open TopologicalSpace
open scoped Classical
universe v
namespace Vote

/-- Choose a representative for each input once. Varying the weights then
gives a single continuous mixture on every finite face, compatible on overlaps. -/
theorem mixtures (μ : Measure X) [IsFiniteMeasure μ] (ha : Splittable μ)
    (J : Type*) [Nonempty J] (I : Type*) :
    ∃ mix : (I → MapSpace μ J) → (I → ℝ) → MapSpace μ J,
      (∀ v s, ContinuousOn (mix v) (MixFace s)) ∧
      ∀ v s w, w ∈ MixFace s → ∀ y : MapSpace μ J, ∀ ε : ℝ, 0 ≤ ε →
        (∀ i, 0 < w i → dist (v i) y ≤ ε) → dist (mix v w) y ≤ 4 * ε := by
  obtain ⟨C,hC,h0,h1,hc⟩ := vote_cut μ ha
  let d := Classical.arbitrary J
  choose r hr using mkLabel_surj μ J
  let F (v : I → MapSpace μ J) (i : I) := r (v i)
  let g (v : I → MapSpace μ J) (w : I → ℝ) : LabelFn X J :=
    if h : ∃ s, w ∈ MixFace s then
      ⟨fun x => select d (accepts C (F v) w x),
        (valid d hC h0 (F v) h.choose_spec).1,(valid d hC h0 (F v) h.choose_spec).2⟩
    else LabelFn.constant X d
  have hg (v) (s : Finset I) (w) (hw : w ∈ MixFace s) (x : X) :
      (g v w).val x = select d (accepts C (F v) w x) := by
    unfold g
    rw [dite_eq_left (show ∃ t, w ∈ MixFace t from ⟨s,hw⟩)]
  refine ⟨fun v w => mkLabel μ (g v w),fun v s => vote_continuous d hC hc s (hg v s),?_⟩
  intro v s w hw y ε _ he
  have h := vote_error μ d h0 h1 hw (hg v s w hw) (r y) ε (fun i hi => by
    unfold F
    rw [hr,hr]
    exact he i hi)
  rwa [hr] at h

end Vote

/-- Absolute extension over an arbitrary metric domain, directly in the
disagreement metric on the original label quotient. -/
theorem mapSpace_extensor (μ : Measure X) [IsFiniteMeasure μ] (ha : Splittable μ)
    (J : Type*) [Nonempty J] : MetricExtensor.{v} (MapSpace μ J) := by
  intro D _ A hA f hf
  let : Nonempty (MapSpace μ J) := ⟨mkLabel μ (LabelFn.constant X (Classical.arbitrary J))⟩
  obtain ⟨mix,hc,hb⟩ := Vote.mixtures μ ha J (↑(Aᶜ) : Type v)
  exact metric_extend_of_mixture hA f hf mix hc hb

theorem mapSpace_retraction (μ : Measure X) [IsFiniteMeasure μ] (ha : Splittable μ)
    (J : Type*) [Nonempty J] {D : Type v} [MetricSpace D]
    {j : MapSpace μ J → D} (hj : IsClosedEmbedding j) :
    ∃ r : D → MapSpace μ J, Continuous r ∧ LeftInverse r j :=
  MetricExtensor.retraction (mapSpace_extensor μ ha J) hj

/-- The complete, noncompact absolute retract and countable self-power
in the proof of Niemiec 4.4, specialized to the discrete target. -/
theorem mapSpace_criteria (μ : Measure X) [IsFiniteMeasure μ] (ha : Splittable μ)
    (hp : 0 < μ univ) (J : Type*) [Nontrivial J] : HilbertCriteria.{v} (MapSpace μ J) := by
  let := mapSpace_complete μ J
  exact ⟨⟨mkLabel μ (LabelFn.constant X (Classical.arbitrary J))⟩,inferInstance,
    mapSpace_noncompact μ J ha hp,mapSpace_extensor μ ha J,mapSpace_power μ ha J⟩

#print axioms Vote.mixtures
#print axioms mapSpace_extensor
#print axioms mapSpace_retraction
#print axioms mapSpace_criteria
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
