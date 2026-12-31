import LRDonor.MeasureSigmaJoin
import LRDonor.OptimalDomination
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace S] in
theorem regular_ac {v w : Measure S} [IsFiniteMeasure v] [IsFiniteMeasure w] [w.Regular]
    (h : v ≪ w) : v.Regular := by
  have e := Measure.withDensity_rnDeriv_eq v w h
  have a : ∫⁻ x, v.rnDeriv w x ∂w ≠ ∞ := by
    have q := measure_ne_top v univ
    conv at q => lhs; rw [← e, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact q
  let : v.InnerRegular := ⟨by
    intro A m r lt
    obtain ⟨δ,d,s⟩ := exists_pos_setLIntegral_lt_of_measure_lt a
      (tsub_pos_iff_lt.mpr lt).ne'
    obtain ⟨K,ka,k,l⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top w A) d.ne'
    have b : v (A \ K) < v A - r := by
      conv_lhs => rw [← e,withDensity_apply _ (m.diff k.isClosed.measurableSet)]
      exact s _ l
    rw [measure_sdiff ka k.isClosed.measurableSet.nullMeasurableSet (measure_ne_top _ _)] at b
    exact ⟨K,ka,k,lt_of_not_ge fun z => (not_lt_of_ge (tsub_le_tsub_left z _)) b⟩⟩
  exact regular_of_finite_innerRegular v

omit [CompactSpace S] in
theorem regular_generated {P : Y → Measure S} [∀ i, IsFiniteMeasure (P i)] [∀ i, (P i).Regular]
    {v : Measure S} [IsFiniteMeasure v] (h : CountablyGeneratedAC P v) : v.Regular := by
  obtain ⟨J,hJ,hac⟩ := h
  let : Countable J := hJ.to_subtype
  obtain ⟨c,pos,b⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable ENNReal.top_ne_zero
    (fun j : J => P j univ) (fun _ => measure_ne_top _ _)
  let w := Measure.sum fun j : J => (c j : ℝ≥0∞) • P j
  let : IsFiniteMeasure w := ⟨by
    unfold w
    simpa [Measure.sum_apply _ MeasurableSet.univ,mul_comm] using b⟩
  let : w.Regular := regular_of_finite_innerRegular w
  apply regular_ac (w := w)
  apply hac.trans
  intro E e
  unfold w at e
  rw [Measure.sum_apply_of_countable,ENNReal.tsum_eq_zero] at e ⊢
  intro j
  simpa [(pos j).ne'] using e j

def AllLifts (P : Y → Measure S) (p : S → X) (μ : Measure X) : Prop :=
  ∀ v : Measure S, IsFiniteMeasure v → v.Regular → v.map p = μ → ∃ y, P y = v

omit [CompactSpace S] [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem AllLifts.complete {P : Y → Measure S} [∀ i, IsFiniteMeasure (P i)] [∀ i, (P i).Regular]
    {p : S → X} {μ : Measure X} (a : AllLifts P p μ) : GeneratedCompleteLiftFamily P p μ :=
  fun v f h => a v f (regular_generated h)
end Lipecki2015
