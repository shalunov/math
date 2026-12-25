module
public import MeasureGeometry
public import Solution
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
@[expose] public section
open Function MeasureTheory Filter Set Topology MeasurableSpace ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory
namespace InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsAndUniversality.MeasureGeometry
noncomputable section

section EssentialBand
variable {W : Type*} [MeasurableSpace W]

theorem positive_density_carrier_controls_both
    (T q : Measure W) [IsFiniteMeasure T] [IsFiniteMeasure q] (ac : q≪T) :
    ∃ A : Set W,MeasurableSet A ∧ T.restrict A≪q ∧ q Aᶜ=0 := by
  let f := q.rnDeriv T
  have mf : Measurable f := Measure.measurable_rnDeriv _ _
  have eq : T.withDensity f=q := Measure.withDensity_rnDeriv_eq _ _ ac
  let A := {w | f w≠0}
  have mA : MeasurableSet A := (measurableSet_eq_fun mf measurable_const).compl
  refine ⟨A,mA,?_,?_⟩
  · intro s hs
    let U := toMeasurable q s
    have mU : MeasurableSet U := measurableSet_toMeasurable _ _
    have z : q U=0 := (measure_toMeasurable _).trans hs
    have ll : (∫⁻ w in U,f w ∂T)=0 := by rwa [← withDensity_apply _ mU,eq]
    have hz := (lintegral_eq_zero_iff mf).1 ll
    have zz : (T.restrict U) A=0 := ae_iff.1 hz
    apply measure_mono_null (subset_toMeasurable q s)
    rw [Measure.restrict_apply mU,inter_comm,← Measure.restrict_apply mA]
    exact zz
  · rw [← eq,withDensity_apply _ mA.compl]
    exact lintegral_eq_zero_of_ae_eq_zero
      ((ae_restrict_mem mA.compl).mono fun _ h=>not_not.1 h)
end EssentialBand
end
end InvariantsUniversality.Transport.JointOptimalLaws
