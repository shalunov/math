import Lipecki2013.Paste
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}

open Lipecki2015
variable {m n : MeasurableSpace Ω}
variable {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ] {U : Set Ω}

open InvariantsAndUniversality.MeasureExtensions

abbrev stone (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] :=
  Lipecki2015.law (A := rawSigmaAlgebra m) (rawBaseMeasureCharge (m := m) μ)

theorem raw_extreme (x : Extensions μ n)
    (e : AffineExtremeLift {v | v.map (rawPureStoneBaseMap m n) = stone μ} x.read) :
    Extreme x := by
  intro y z a b ha hb h q
  have w := (Family.mix_iff a b y z x).mp q
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul] at w
  obtain ⟨u,t⟩ := e y.read y.marginal z.read z.marginal a b
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast h) w.symm
  exact ⟨Family.read_injective u,Family.read_injective t⟩

theorem extreme_carried (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]
    {C : Set (RawPureJoinStone m n)} (cl : IsClosed C)
    (cover : rawPureClosedCarrier (stone μ) ⊆ rawPureStoneBaseMap m n '' C) :
    ∃ x : Extensions μ n, Extreme x ∧ x.read Cᶜ = 0 := by
  let p := rawPureStoneBaseMap m n
  have hp : Surjective p := rawStoneRestrict_surjective _ (rawPureStoneInclusion m n)
  obtain ⟨v,f,r,mv,q,e,_⟩ := compactRadon_carrier_maximizing_extreme p hp (stone μ) cl.isCompact
  obtain ⟨x,hx⟩ := Family.all (rawBaseMeasureCharge μ) (rawPureStoneInclusion m n) v f r mv
  refine ⟨x,raw_extreme x (by rwa [hx]),?_⟩
  rw [hx]
  have z : (stone μ) (p '' C)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr cover) (rawPureClosedCarrier_conull _)
  have a : ∀ᵐ y ∂stone μ, y ∈ p '' C := ae_iff.mpr z
  rw [Measure.restrict_eq_self_of_ae_mem a,← mv] at q
  have t := congrArg (fun m : Measure (RawPureBaseStone _) => m univ) q
  rw [Measure.map_apply p.continuous.measurable MeasurableSet.univ,
    Measure.map_apply p.continuous.measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ] at t
  rw [measure_compl cl.measurableSet (measure_ne_top _ _),t,tsub_self]

theorem extreme_exists (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (n : MeasurableSpace Ω) :
    ∃ x : Extensions μ n, Extreme x := by
  have p : Surjective (rawPureStoneBaseMap m n) :=
    rawStoneRestrict_surjective _ (rawPureStoneInclusion m n)
  obtain ⟨x,hx,_⟩ := extreme_carried (n := n) μ isClosed_univ (by rw [Set.image_univ]; exact fun y _ => p y)
  exact ⟨x,hx⟩

end Lipecki2013
