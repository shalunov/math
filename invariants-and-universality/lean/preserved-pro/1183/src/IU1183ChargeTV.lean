module
public import IU1183WeakStar
import all IU1183WeakStar
import all Solution

@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Function Filter
open InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal symmDiff
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 600000

private theorem overlap_extremum {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : μ univ = ν univ) :
    (∀ E, |μ.real E - ν.real E| ≤ overlapDistance μ ν) ∧
      ∃ D, MeasurableSet D ∧ μ.real D - ν.real D = overlapDistance μ ν := by
  let c := μ ⊓ ν
  let u := μ - c
  let v := ν - c
  have hu : u + c = μ := Measure.sub_add_cancel_of_le inf_le_left
  have hv : v + c = ν := Measure.sub_add_cancel_of_le inf_le_right
  have eu (E : Set S) : u.real E + c.real E = μ.real E := by
    rw [← measureReal_add_apply,hu]
  have ev (E : Set S) : v.real E + c.real E = ν.real E := by
    rw [← measureReal_add_apply,hv]
  have ou : u.real univ = overlapDistance μ ν := by
    change u.real univ = μ.real univ - c.real univ
    linarith [eu univ]
  have ov : v.real univ = overlapDistance μ ν := by
    have e : μ.real univ = ν.real univ := congrArg ENNReal.toReal hm
    linarith [eu univ,ev univ]
  constructor
  · intro E
    have su : u.real E ≤ u.real univ := measureReal_mono (subset_univ E)
    have sv : v.real E ≤ v.real univ := measureReal_mono (subset_univ E)
    apply abs_le.mpr
    constructor
    · linarith [eu E,ev E,show 0 ≤ u.real E from ENNReal.toReal_nonneg]
    · linarith [eu E,ev E,show 0 ≤ v.real E from ENNReal.toReal_nonneg]
  · obtain ⟨D,mD,hd,hc⟩ := (show u.MutuallySingular v from finite_measure_meet_residuals_singular μ ν)
    have hz : u.real D = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hd
    have hw : v.real Dᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hc
    refine ⟨Dᶜ,mD.compl,?_⟩
    linarith [eu Dᶜ,ev Dᶜ,measureReal_add_measureReal_compl (μ := u) mD]

/-- Total variation computed on the actual events of the charge algebra
agrees with the overlap metric on the two full regular Stone laws. -/
theorem eventTV_eq_overlapDistance {Ω : Type*} {B : ConcreteSetAlgebra Ω}
    (ρ σ : FinitePositiveEventCharge B)
    (hm : ρ.value ⟨univ,B.univ_mem⟩ = σ.value ⟨univ,B.univ_mem⟩) :
    eventTV ρ σ = overlapDistance (stoneLaw ρ) (stoneLaw σ) := by
  let μ := stoneLaw ρ
  let ν := stoneLaw σ
  let : μ.Regular := (rawChargeRadon ρ).2
  let : ν.Regular := (rawChargeRadon σ).2
  let : (μ + ν).Regular := regular_of_finite_innerRegular _
  have he : μ univ = ν univ :=
    (rawChargeRadon_mass ρ).trans (hm.trans (rawChargeRadon_mass σ).symm)
  obtain ⟨ub,D,mD,hd⟩ := overlap_extremum μ ν he
  have a (E : B.Event) : μ.real (rawStoneHat B E) = (ρ.value E).toReal :=
    congrArg ENNReal.toReal (rawChargeRadon_hat ρ E)
  have b (E : B.Event) : ν.real (rawStoneHat B E) = (σ.value E).toReal :=
    congrArg ENNReal.toReal (rawChargeRadon_hat σ E)
  let s := range fun E => |(ρ.value E).toReal - (σ.value E).toReal|
  have bound : overlapDistance μ ν ∈ upperBounds s := by
    rintro _ ⟨E,rfl⟩
    change |(ρ.value E).toReal - (σ.value E).toReal| ≤ _
    rw [← a,← b]
    exact ub _
  change sSup s = overlapDistance μ ν
  have hs : s.Nonempty := ⟨_,mem_range_self (⟨univ,B.univ_mem⟩ : B.Event)⟩
  apply le_antisymm (csSup_le hs bound)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨E,hE⟩ := hat_approx (μ + ν) mD (ENNReal.ofReal_pos.mpr hε).ne'
  let C := rawStoneHat B E
  have mC : MeasurableSet C := (rawStoneHat_isClopen B E).isOpen.measurableSet
  have hsmall : (μ + ν).real (D ∆ C) < ε := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hE
    rwa [ENNReal.toReal_ofReal hε.le] at h
  rw [measureReal_add_apply] at hsmall
  have hμ := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
    mD.nullMeasurableSet mC.nullMeasurableSet
  have hν := abs_measureReal_sub_le_measureReal_symmDiff (μ := ν)
    mD.nullMeasurableSet mC.nullMeasurableSet
  have hc : |μ.real C - ν.real C| ≤ sSup s := by
    rw [show μ.real C = _ from a E,show ν.real C = _ from b E]
    exact le_csSup (show BddAbove s from ⟨_,bound⟩) (mem_range_self E)
  linarith [(abs_le.mp hμ).2,(abs_le.mp hν).1,(le_abs_self _).trans hc]

#print axioms eventTV_eq_overlapDistance
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
