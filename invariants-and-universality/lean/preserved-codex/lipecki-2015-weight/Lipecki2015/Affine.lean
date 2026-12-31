import Lipecki2015.Family
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
set_option maxSynthPendingDepth 5

variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω}
  {c d : FinitePositiveEventCharge A} {i : A.events ⊆ B.events}
  {b : RawStoneSpace A → ℝ≥0∞}

namespace Family
/-- Convex combination on the original algebra, tested at every event. -/
def Mix (a t : ℝ≥0) (x y z : Family c i) : Prop :=
  ∀ E : B.Event, z.raw.value E = a • x.raw.value E + t • y.raw.value E

theorem mix_iff (a t : ℝ≥0) (x y z : Family c i) :
    Mix a t x y z ↔ z.read = a • x.read + t • y.read := by
  let v := a • x.read + t • y.read
  let : IsFiniteMeasure v := by unfold v; infer_instance
  let : v.Regular := regular_of_finite_innerRegular v
  constructor
  · intro m
    have e : z.raw = charge v := by
      apply FinitePositiveEventCharge.ext_value
      intro E
      rw [m E,← law_hat,← law_hat,← law_hat (charge v),law_charge]
      rfl
    unfold read
    rw [e,law_charge]
    rfl
  · intro e E
    rw [← law_hat,← law_hat,← law_hat]
    change z.read _ = _
    rw [e]
    rfl

def Affine {c d : FinitePositiveEventCharge A} (f : Family c i → Family d i) : Prop :=
  ∀ (a t : ℝ≥0), a+t = 1 → ∀ x y z, Mix a t x y z → Mix a t (f x) (f y) (f z)

theorem affine_homeo (h : Change (law c) (law d) b) (i : A.events ⊆ B.events) :
    Affine (homeo h i) := by
  intro a t _ x y z m
  rw [mix_iff] at m ⊢
  change (reweight h i z).read = a • (reweight h i x).read + t • (reweight h i y).read
  simp only [reweight_read,m,withDensity_add_measure,← Measure.coe_nnreal_smul,
    withDensity_smul_measure]

theorem homeo_rank (h : Change (law c) (law d) b) (i : A.events ⊆ B.events)
    (G : Set (Set (RawStoneSpace B))) (n : ℕ) (R : Set (RawStoneSpace A)) :
    ObservationRankLevel (read (c := c) (i := i)) (rawStoneRestrict A i) (law c) G n R ↔
    ObservationRankLevel (read (c := d) (i := i)) (rawStoneRestrict A i) (law d) G n R :=
  h.rank_iff (rawStoneRestrict A i).continuous.measurable marginal (homeo h i).toEquiv
    (reweight_read h i) G n R

theorem homeo_mass (h : Change (law c) (law d) b) (i : A.events ⊆ B.events)
    (x : Family c i) (E : B.Event) :
    ((homeo h i x).raw).value E =
      ∫⁻ s in rawStoneHat B E, b (rawStoneRestrict A i s) ∂x.read := by
  rw [← law_hat]
  change (reweight h i x).read _ = _
  rw [reweight_read,withDensity_apply _ (rawStoneHat_isClopen B E).isClosed.measurableSet]
  rfl
end Family
end Lipecki2015
