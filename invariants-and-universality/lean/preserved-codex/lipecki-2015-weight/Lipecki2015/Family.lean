import Lipecki2015.Continuity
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

instance stoneBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
instance (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

def law (c : FinitePositiveEventCharge A) : Measure (RawStoneSpace A) :=
  (rawChargeRadon c).1

instance (c : FinitePositiveEventCharge A) : IsFiniteMeasure (law c) := (rawChargeRadon c).1.2
instance (c : FinitePositiveEventCharge A) : (law c).Regular := (rawChargeRadon c).2

theorem law_hat (c : FinitePositiveEventCharge A) (u : A.Event) :
    law c (rawStoneHat A u) = c.value u := rawChargeRadon_hat c u

theorem law_injective : Injective (law (A := A)) := by
  intro c d h
  apply FinitePositiveEventCharge.ext_value
  intro u
  rw [← law_hat,← law_hat,h]

def charge {A : ConcreteSetAlgebra Ω} (μ : Measure (RawStoneSpace A))
    [f : IsFiniteMeasure μ] [r : μ.Regular] : FinitePositiveEventCharge A :=
  radonRawCharge ⟨⟨μ,f⟩,r⟩

@[simp] theorem law_charge {A : ConcreteSetAlgebra Ω} (μ : Measure (RawStoneSpace A))
    [IsFiniteMeasure μ] [μ.Regular] : law (charge μ) = μ := by
  rw [law,charge,rawChargeRadon_of_radonRawCharge]
  rfl

/-- The original extension set, equipped with the induced Banach weak topology. -/
def Family (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events) :=
  RawChargeExtensions c i

namespace Family
def raw (x : Family c i) : FinitePositiveEventCharge B := x.val
def read (x : Family c i) := law x.raw
instance (x : Family c i) : IsFiniteMeasure x.read := inferInstanceAs (IsFiniteMeasure (law x.raw))
instance (x : Family c i) : x.read.Regular := inferInstanceAs (law x.raw).Regular

def weak (x : Family c i) := radonBanachWeak x.read

instance (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events) :
    TopologicalSpace (Family c i) := TopologicalSpace.induced weak inferInstance

theorem continuous_weak : Continuous (weak (c := c) (i := i)) := continuous_induced_dom

theorem read_injective : Injective (read (c := c) (i := i)) :=
  fun _ _ h => Subtype.ext (law_injective h)

theorem marginal (x : Family c i) : x.read.map (rawStoneRestrict A i) = law c :=
  (rawChargeRadon_map_iff c i x.raw).mpr x.property

theorem all (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events) :
    AllLifts (read (c := c) (i := i)) (rawStoneRestrict A i) (law c) := by
  intro v f r h
  refine ⟨⟨charge v,(rawChargeRadon_map_iff c i _).mp ?_⟩,law_charge v⟩
  change (law (charge v)).map (rawStoneRestrict A i) = law c
  rwa [law_charge]

instance (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events) : Nonempty (Family c i) := by
  obtain ⟨v,f,r,h⟩ := compactRadon_lift_of_surjective (rawStoneRestrict A i)
    (rawStoneRestrict_surjective A i) (law c)
  obtain ⟨x,_⟩ := all c i v f r h
  exact ⟨x⟩

theorem range_weak (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events) :
    range (weak (c := c) (i := i)) = rawExtensionBanachWeakBody c i := rfl

theorem exists_weight (h : Change (law c) (law d) b) (x : Family c i) :
    ∃ z : Family d i, z.read = x.read.withDensity (b ∘ rawStoneRestrict A i) := by
  have hp := (rawStoneRestrict A i).continuous.measurable
  let := h.image_finite hp x.marginal
  exact all d i _ this (regular_ac (withDensity_absolutelyContinuous _ _)) (h.marginal hp x.marginal)

def reweight (h : Change (law c) (law d) b) (i : A.events ⊆ B.events) (x : Family c i) :
    Family d i := (exists_weight h x).choose

theorem reweight_read (h : Change (law c) (law d) b) (i : A.events ⊆ B.events) (x : Family c i) :
    (reweight h i x).read = x.read.withDensity (b ∘ rawStoneRestrict A i) :=
  (exists_weight h x).choose_spec

theorem continuous_reweight (h : Change (law c) (law d) b) (i : A.events ⊆ B.events) :
    Continuous (reweight h i) := by
  apply continuous_induced_rng.mpr
  exact h.weak (Q := fun x => (reweight h i x).read) marginal (reweight_read h i) continuous_weak

def homeo (h : Change (law c) (law d) b) (i : A.events ⊆ B.events) :
    Family c i ≃ₜ Family d i where
  toFun := reweight h i
  invFun := reweight h.symm i
  left_inv := by
    intro x
    apply read_injective
    rw [reweight_read,reweight_read,h.undo (rawStoneRestrict A i).continuous.measurable x.marginal]
  right_inv := by
    intro x
    apply read_injective
    rw [reweight_read,reweight_read]
    simpa only [inv_inv] using h.symm.undo (rawStoneRestrict A i).continuous.measurable x.marginal
  continuous_toFun := continuous_reweight h i
  continuous_invFun := continuous_reweight h.symm i

end Family
end Lipecki2015
